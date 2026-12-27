"""Check the zero invariant for both is_word flops from HumaCircuit.v.

This standalone two-state check interprets only the unsigned operations of
the selected cone. It treats unrelated data, including mux controls, as
arbitrary. The Rocq proof of ExDivTrace.writeback uses only_rv32 explicitly.
Run from the project root with python3 scripts/huma_div_check.py.
Use --emit to regenerate the multi-file Rocq certificates in proof/, or
--emit DIR to inspect a separate copy. Rocq checks every hint against the netlist.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re

RESET_N = 2
TARGETS = {236718, 236834}
DECODE = {135144, 137644, 140130, 142650, 145169, 147723, 150249, 152747}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows():
    circuit = Path("verification/dut/HumaCircuit.v").read_text()
    require(f"Definition reset_n_id := {RESET_N}." in circuit, "unexpected reset")
    part_ids = re.findall(r"Definition chunk\d+ .*? := List.concat \[(.*?)\]\.", circuit)
    order = re.search(r"Definition cells := (.*?)\.", circuit)[1]
    require(order.split(" ++ ") == [f"chunk{i}" for i in range(len(part_ids))], order)
    parts = dict(re.findall(r"Definition (cells_part\d+) := \[(.*?)\]\.", circuit))
    keys = [name for chunk in part_ids for part in chunk.split(";") for name in parts[part].split(";")]
    pages = dict(re.findall(r'Definition (cells_\d+) := "([^"]*)"%pstring\.', circuit))
    require(keys == [f"cells_{i}" for i in range(len(pages))], "unexpected page order")
    rows = {}
    for page, name in enumerate(keys):
        for index, line in enumerate(pages[name].splitlines()):
            match = re.search(r"(\d+),(\d+)([=!])$", line)
            if not match:
                continue  # array writes cannot be used by this checker
            key, width, kind = match.groups()
            require(int(key) not in rows, f"duplicate {key}")
            rows[int(key)] = (int(width), kind == "!", line[:match.start()], page, index)
    return rows


def parse(rows, code):
    """Return (width, operator, arguments) for the postfix RV.token subset."""
    stack = []
    pos = 0
    for token in re.finditer(r"(?:\d+,)?\d+[cvjrb]|\?", code):
        require(token.start() == pos, f"unsupported expression {code[pos:pos+40]}")
        pos = token.end()
        op = token[0][-1]
        args = list(map(int, token[0][:-1].split(","))) if op != "?" else []
        if op == "v":
            key, = args
            width = 1 if key == RESET_N else rows[key][0]
            node = width, op, key
        elif op == "c":
            width, value = args
            require(0 <= value < 2**width, "literal overflow")
            node = width, op, value
        elif op == "r":
            off, width = args
            source = stack.pop()
            require(off + width <= source[0], "invalid slice")
            node = width, op, (source, off)
        elif op == "?":
            no, yes, cond = stack.pop(), stack.pop(), stack.pop()
            require(no[0] == yes[0] and cond[0] == 1, "invalid mux")
            node = no[0], op, (cond, yes, no)
        else:
            right, left = stack.pop(), stack.pop()
            if op == "j":
                width, low = args
                require(width == left[0] + right[0] and low == right[0], "invalid join")
                node = width, op, (left, right)
            else:
                code_op, = args
                require(code_op in (11, 12) and left[0] == right[0], "invalid binary")
                node = left[0], "&" if code_op == 11 else "|", (left, right)
        stack.append(node)
    require(pos == len(code) and len(stack) == 1, "bad postfix encoding")
    return stack.pop()


def dependencies(node, bit, reset):
    width, op, args = node
    require(0 <= bit < width, "bit out of bounds")
    if op == "v":
        return {(args, bit)}
    if op == "c":
        require((args >> bit) & 1 == 0, "non-zero constant")
        return set()
    if op == "r":
        return dependencies(args[0], args[1] + bit, reset)
    if op == "?":
        cond, yes, no = args
        if reset and cond == (1, "v", RESET_N):
            return dependencies(no, bit, reset)
        return dependencies(yes, bit, reset) | dependencies(no, bit, reset)
    a, b = args
    if op == "j":
        return dependencies(b, bit, reset) if bit < b[0] else dependencies(a, bit - b[0], reset)
    if op == "&":
        return dependencies(a, bit, reset)  # one zero operand suffices
    require(op == "|", op)
    return dependencies(a, bit, reset) | dependencies(b, bit, reset)


def cone(rows):
    """Collect FF roots and topologically order each combinational fan-in."""
    flops, roots, order = {}, {}, []
    seen, active = set(), set()

    def visit(pair):
        if pair in seen:
            return
        require(pair not in active, f"combinational cycle {pair}")
        active.add(pair)
        key, bit = pair
        width, ff, code, _, _ = rows[key]
        node = parse(rows, code)
        require(node[0] == width, f"bad width at {pair}")
        deps = sorted(dependencies(node, bit, False))
        if ff:
            flops[pair] = deps
        else:
            for child in deps:
                visit(child)
            order.append(pair)
        active.remove(pair)
        seen.add(pair)

    for key in sorted(TARGETS):
        visit((key, 0))
    while set(flops).difference(roots):
        for pair in sorted(set(flops).difference(roots)):
            roots[pair] = flops[pair]
            for child in roots[pair]:
                visit(child)
    require(all((k, 0) in flops for k in TARGETS), "missing output flop")
    require(all((k, 0) in seen for k in DECODE), "missing decoded lane")
    # Base case. During reset no next-state bit depends on a previous FF.
    for pair in flops:
        for key, bit in flops[pair]:
            _, ff, code, _, _ = rows[key]
            require(not ff and not dependencies(parse(rows, code), bit, True),
                    f"reset base not established for {pair}")
    return sorted(flops), order


BLOCK = 100
HEADER = """From Stdlib Require Import List ZArith.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
Import ListNotations ExDivZero ExDivShape.
Local Open Scope Z_scope.
"""


def locations(rows, bits):
    """Include the equation and every width lookup, even on unselected branches."""
    keys = {k for k, _ in bits}
    for k, _ in bits:
        keys.update(int(x) for x in re.findall(r'(\d+)v', rows[k][2]))
    keys.discard(RESET_N)
    pages = defaultdict(list)
    for k in keys:
        pages[rows[k][3]].append(rows[k][4])
    groups = ';\n'.join(f' ({p},[' + ';'.join(map(str, sorted(ns))) + '])'
                         for p, ns in sorted(pages.items()))
    return 'Definition locations := [\n' + groups + '].'


def bit_lists(name, bits):
    chunks, text = [], []
    for i in range(0, len(bits), BLOCK):
        chunks.append(f'{name}{i}')
        text.append(f'Definition {name}{i} := [')
        text.append(';\n'.join('  ' + ';'.join(f'({x},{b})' for x, b in bits[j:j+10])
                               for j in range(i, min(i+BLOCK, len(bits)), 10)))
        text.append('].')
    text.append(f'Definition {name} := List.concat [' + ';'.join(chunks) + '].')
    return '\n'.join(text) + '\n'


def certificates(rows, flops, logic):
    roots = sorted({pair for k, i in flops
                    for pair in dependencies(parse(rows, rows[k][2]), i, False)})
    blocks = [logic[i:i+BLOCK] for i in range(0, len(logic), BLOCK)]
    n = len(blocks)
    require(n > 0, "expected a nonempty divider cone")
    data = HEADER + 'Module ExDivRowsData.\n'
    for name, bits in [('ff', flops), ('rst', roots), ('comb', logic)]:
        data += bit_lists(name, bits)
    data += """
(* A block may build its own submap of the actual decoded rows. Its
   exact input and output facts are retained at block boundaries. *)
Inductive path : facts -> list (Z*Z) -> facts -> Prop :=
| block m f xs : consistent m -> loop m false f xs=true ->
    path f xs (fold_left seed xs f)
| append f g h xs ys : path f xs g -> path g ys h -> path f (xs++ys) h.
Definition state0 := fold_left seed ff blank.
"""
    for i in range(n):
        data += f'Definition state{i+1} := fold_left seed comb{i*BLOCK} state{i}.\n'
    yield 'Data', data + 'End ExDivRowsData.\n'
    for i, bits in enumerate(blocks):
        yield f'Part{i}', HEADER + f"""From Huma Require Import HumaDutExDivRowsData.
Import ExDivRowsData.
Module ExDivRowsPart{i}.
{locations(rows, bits)}
Lemma checked : path state{i} comb{i*BLOCK} state{i+1}.
Proof. apply (block (prepare locations));[apply prepared|vm_compute;reflexivity]. Qed.
End ExDivRowsPart{i}.
"""
    imports = '\n'.join(f' HumaDutExDivRowsPart{i}' for i in range(n))
    chain = ' ++ '.join(f'comb{i*BLOCK}' for i in range(n))
    steps = ''.join(f'    refine (append _ _ _ _ _ ExDivRowsPart{i}.checked _).\n'
                    for i in range(n-1))
    a, b = sorted(TARGETS)
    yield '', HEADER + rf"""From Huma Require Import HumaDutExDivRowsData
{imports}.
Module ExDivRows.
Include ExDivRowsData.
{locations(rows, flops + roots)}
Definition outputs_ok m f := forallb (fun a=>certified m f false true (fst a) (snd a)) ff.
Definition test :=
  let m := prepare locations in
  batch m ff blank true rst=true /\
  path state0 comb state{n} /\
  outputs_ok m state{n}=true /\
  has state0 {a} 0=true /\ has state0 {b} 0=true.
Lemma tested : test.
Proof.
  unfold test. split;[vm_compute;reflexivity|]. split.
  - change (path state0 ({chain}) state{n}).
{steps}    exact ExDivRowsPart{n-1}.checked.
  - split;[vm_compute; reflexivity|]. split;vm_compute;reflexivity.
Qed.
End ExDivRows.
"""


def emit(rows, flops, logic, dest):
    files = {f'HumaDutExDivRows{name}.v': text
             for name, text in certificates(rows, flops, logic)}
    stale = sorted(p.name for p in dest.glob('HumaDutExDivRowsPart[0-9]*.v')
                   if p.name not in files)
    require(not stale, f"unexpected old certificate blocks in {dest}: {stale}")
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (dest / name).write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, nargs="?", const=Path("proof"), metavar="DIR",
                        help="write the Rocq search hints (default directory: proof/)")
    args = parser.parse_args()
    netlist = read_rows()
    regs, logic = cone(netlist)
    if args.emit is not None:
        emit(netlist, regs, logic, args.emit)
    else:
        print(f"PASS is_word=0 after initial reset for both dividers, {len(regs)} flops, "
              f"{len(logic)} combinational bits, {len(DECODE)} decode lanes")
