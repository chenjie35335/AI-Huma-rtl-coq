#!/usr/bin/env python3
"""Elaborate the joined RV32 SoC into a paged native VerilRocq module.

Needs pyosys==0.72. Slang elaborates SV packages, arrays, hierarchical
reads and generate loops. A word-level (no technology mapping) JSON
netlist supplies wiring and cell widths to HumaRTLIL.v. Each internal
signal is one cell output, so its writer is unique by construction.
"""
import argparse
import collections
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from array import array

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, 'build/huma_deps')
RTL = Path('build/rv32/rtl')
STAGE = Path('build/huma_join')
WORK = Path('build/huma_dut')
REF = Path('verification/reference/CheckerWithAction.sv')
DUT = Path('verification/dut')
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def sources(join):
    files = sorted(RTL.rglob('*.sv'),
                   key=lambda p: (p.name != 'ttg_cfg_pkg.sv', not p.name.endswith('_pkg.sv'), p))
    if join:
        subprocess.run(['scripts/huma_join.py'], check=True)
        files = [STAGE / p.name if p.name in ('core_top.sv', 'soc_top.sv', 'dcache.sv')
                 else p for p in files] + [REF]
    # The original all-entry reset otherwise costs a write port per entry.
    # Address i maps to [E*i +: E]. The element type, INIT and the order of
    # synchronous writes are unchanged. Reject any changes to the original.
    mem = RTL / 'frontend/bpu/bpu_mem.sv'
    assert digest(mem) == '5c1452a4df28c83d8117e490c5835509bcc9d464b7bf70532773af5f4a9f2894'
    packed = WORK / 'bpu_mem.sv'
    packed.write_text(mem.read_text().split('  T mem_q')[0] + """
  localparam int E = $bits(T);
  logic [E * DEPTH-1:0] mem_q;
  for (genvar r = 0; r < N_RD; r++) begin : g_rd
    assign rd_data[r] = T'(mem_q[E * rd_addr[r] +: E]);
  end
  always_ff @(posedge clk) begin
    if (!rst_n) mem_q <= {DEPTH{INIT}};
    else for (int p = 0; p < N_WR; p++) if (wr_en[p])
      mem_q[E * wr_addr[p] +: E] <= wr_data[p];
  end
endmodule
`default_nettype wire
""")
    files[files.index(mem)] = packed
    # Slang's --no-implicit-memories over-approximates a variable set
    # index as writing every way in every g_way instance (6272 conflicting
    # drivers in the original netlist). Give each way its own array.
    ub = RTL / 'frontend/bpu/bpu_ub_tab.sv'
    assert digest(ub) == 'b801bf7391cd2be248f4878607c087146888b2444e362142878f60768a7379ce'
    per_way = WORK / ub.name
    text = ub.read_text().replace('  ub_ent_t mem_q [SETS][WAYS];', '')
    text = text.replace('begin : g_way', 'begin : g_way\n    ub_ent_t mem_q [SETS];')
    text, count = re.subn(r'(mem_q\[\w+\])\[w\]', r'\1', text)
    assert count == 4
    per_way.write_text(text)
    files[files.index(ub)] = per_way
    # Keep the five LLC tables as native arrays, including all 4096 sets.
    llc = RTL / 'memsys/axi_llc/axi_llc_tables.sv'
    assert digest(llc) == '20407a262c694d52c044d60aef64bf58a38819804ec363de3278347d7184067b'
    text, count = re.subn(r'^  (?=.*_q \[SETS\])', '  (* ram_style = "block" *) ',
                          llc.read_text(), flags=re.M)
    assert count == 5
    (WORK / llc.name).write_text(text)
    files[files.index(llc)] = WORK / llc.name
    return files


def elaborate(top, files, target):
    from pyosys import libyosys as y
    from importlib.metadata import version
    assert version('pyosys') == '0.72'
    d = y.Design()
    # Unselected constant KIND arms in exu_ctrl_fu_in contain out of
    # bounds accesses for other FU kinds. Unknown bits remain symbolic.
    commands = [
        f'read_slang -Wno-index-oob --top {top} -D HUMA_WALK -D HUMA_PC_CONTINUITY '
        '-D TTG_EBREAK_TRAP -Iverification/rtl -Ibuild/huma_join -Ibuild/rv32/rtl/common '
        '--unroll-limit 200000 --no-implicit-memories ' + ' '.join(map(str, files)),
        f'hierarchy -top {top}', 'setattr -set keep 1 w:*huma_*',
        'opt -fast -keepdc -nodffe -nosdff', 'stat', f'write_json {target}']
    for command in commands:
        y.run_pass(command, d)


UNARY = 'not logic_not neg reduce_and reduce_or reduce_xor'.split()
BINARY = ('add sub mul div mod eq ne lt le gt ge and or xor logic_and logic_or '
          'shl shr sshr').split()


def const(w, n):
    if n and n.bit_length() == w and n == (1 << w) - 1:
        return f'{w}o'
    return f'{w},{n}c'


def binary(op, a, b):
    return f'{a}{b}{BINARY.index(op)}b'


def cond(c, t, f):
    return f'{c}{t}{f}?'


def shift(a, b, bw, w, op, signed=False):
    # VerilRocq evaluates both branches of ?: . Cap left shifts before
    # evaluating them so an out-of-range shift cannot allocate 2^32 bits.
    if op == 'shl' or signed:
        count = binary('sub', const(bw, 0), b) + f'{bw}n' if signed else b
        small = binary('lt', count, const(32, w))
        shifted = binary('shl', a, cond(small, count, const(32, w)))
        if op == 'shl':
            return shifted
        return cond(f'{b}{bw-1},1r', shifted, binary('shr', a, b))
    return binary(op, a, b)


class Netlist:
    def __init__(self, module):
        self.inputs = {}
        self.outputs = {}
        self.cells = module['cells']
        self.index = {}
        self.widths = [0]
        self.unknowns = 0
        self.properties = []
        self.memory = {}
        self.written = set()
        self.mapping = array('Q', [0])
        self.ports = module['ports']
        self.observed = {k: v for k, v in module['netnames'].items()
                         if re.search(r'(^|\.)huma_\w+(\[\d+\])*$', k)}
        self.clocks = [self.ports[k]['bits'] for k in ('clk', 'clk_cpu') if k in self.ports]
        for k, v in module['netnames'].items():
            if 'init' in v.get('attributes', {}):
                raise ValueError(f'unexpected initialization on {k}')
        for name, p in self.ports.items():
            if p['direction'] == 'input':
                if name != 'clk_cpu':
                    self.inputs[name] = self.driver(p['bits'])
            else:
                assert p['direction'] == 'output'
        for name, mem in module.get('memories', {}).items():
            assert mem['size'] == 4096 and mem['start_offset'] == 0
            self.memory[name] = self.fresh(mem['width'])
        for k, cell in self.cells.items():
            outputs = [key for key, mode in cell['port_directions'].items() if mode == 'output']
            if cell['type'] in ('$check', '$assert', '$assume', '$memwr_v2'):
                assert not outputs
                continue
            key, = outputs
            assert key in ('Q', 'Y', 'DATA')
            self.index[k] = self.driver(cell['connections'][key])

    def fresh(self, w):
        assert w > 0
        self.widths.append(w)
        return len(self.widths) - 1

    def unknown(self, w):
        idx = self.fresh(w)
        self.unknowns += 1
        self.inputs[f'unknown_{self.unknowns}'] = idx
        return f'{idx}v'

    def driver(self, bits):
        idx = self.fresh(len(bits))
        mx = max(bits)
        if mx >= len(self.mapping):
            self.mapping.extend(array('Q', [0]) * (mx - len(self.mapping) + 4096))
        base = idx << 32
        for off, b in enumerate(bits):
            if self.mapping[b]:
                raise ValueError(f'multiple drivers at bit {b}')
            self.mapping[b] = base + off
        return idx

    def expr(self, bits):
        parts = []
        i = 0
        n = len(bits)
        while i < n:
            j = i + 1
            b = bits[i]
            if isinstance(b, int):
                k = self.mapping[b]
                if not k:
                    raise ValueError(f'undriven bit {b}')
                while j < n and isinstance(bits[j], int) and self.mapping[bits[j]] == k + j - i:
                    j += 1
                idx, offset = k >> 32, k & 0xffffffff
                val = f'{idx}v'
                if j-i != self.widths[idx]:
                    val += f'{offset},{j-i}r'
            elif b in ('0', '1'):
                while j < n and bits[j] in ('0', '1'):
                    j += 1
                val = const(j-i, int(''.join(bits[i:j][::-1]), 2))
            elif b == 'x':
                while j < n and bits[j] == 'x':
                    j += 1
                val = self.unknown(j-i)
            else:
                raise ValueError(b)
            parts.append((val, j-i))
            i = j
        # Balanced concatenation via widen, shift, OR. Native Pfv concat
        # produces HMapArr, which is not a scalar packed bit vector.
        while len(parts) > 1:
            nxt = []
            for i in range(1, len(parts), 2):
                lo, lw = parts[i-1]
                hi, hw = parts[i]
                nxt.append((f'{hi}{lo}{hw+lw},{lw}j', hw+lw))
            if len(parts) % 2:
                nxt.append(parts[-1])
            parts = nxt
        return parts[0][0]

    def output(self, name, bits, expr=None):
        idx = self.fresh(len(bits))
        assert name not in self.outputs
        self.outputs[name] = (idx, self.expr(bits) if expr is None else expr)
        return idx

    def cell(self, name, cell):
        op = cell['type'].removeprefix('$')
        conn = cell['connections']
        par = cell['parameters']
        if op in ('memrd_v2', 'memwr_v2'):
            mem = self.memory[par['MEMID'].removeprefix('\\')]
            w = self.widths[mem]
            assert len(conn['DATA']) == w and len(conn['ADDR']) == 12
            addr = self.expr(conn['ADDR'])
            old = f'{mem}v{addr}@'
            if op == 'memrd_v2':
                assert not int(par['CLK_ENABLE'], 2) and conn['EN'] == ['1']
                assert conn['ARST'] == conn['SRST'] == ['0']
                return f'{old}{self.index[name]},{w}='
            assert int(par['CLK_ENABLE'], 2) and int(par['CLK_POLARITY'], 2)
            assert conn['CLK'] in self.clocks and len(conn['EN']) == w
            assert mem not in self.written
            self.written.add(mem)
            en = self.expr(conn['EN'])
            data = self.expr(conn['DATA'])
            update = binary('or', binary('and', en, data), binary('and', en+'0u', old))
            return f'{addr}{update}{mem},{w}#'
        if op in ('check', 'assert', 'assume'):
            if op == 'check':
                op = par['FLAVOR'].strip()
                assert int(par['TRG_ENABLE'], 2) and int(par['TRG_POLARITY'], 2) == 1
                assert conn['TRG'] in self.clocks
            assert op in ('assert', 'assume') and len(conn['A']) == len(conn['EN']) == 1
            k = len(self.properties)
            guard = self.output(f'{op}_{k}_enable', conn['EN'])
            predicate = self.output(f'{op}_{k}_value', conn['A'])
            self.properties.append((op, guard, predicate, cell['attributes'].get('src'), name))
            return None
        idx = self.index[name]
        w = self.widths[idx]
        if op == 'dff':
            assert conn['CLK'] in self.clocks and int(par['CLK_POLARITY'], 2)
            return f"{self.expr(conn['D'])}{idx},{w}!"
        a = self.expr(conn['A'])
        b = self.expr(conn['B']) if 'B' in conn and op != 'pmux' else None
        s = self.expr(conn['S']) if 'S' in conn else None
        wa = len(conn['A'])
        wb = len(conn.get('B', []))
        sa = int(par.get('A_SIGNED', '0'), 2)
        sb = int(par.get('B_SIGNED', '0'), 2)
        def extend(v, signed, orig, target):
            if signed:
                v += 's'
            return f'{v}{target}a' if target > orig else v
        if op == 'mux':
            y = cond(s, b, a)
        elif op == 'bwmux':
            y = binary('or', binary('and', s, b), binary('and', s+'0u', a))
        elif op == 'pmux':
            # Yosys defines simultaneous selects as don't care.
            sw = len(conn['S'])
            y = a
            for i in range(sw):
                val = self.expr(conn['B'][i*w:(i+1)*w])
                y = cond(f'{s}{i},1r', val, y)
            if sw > 1:
                collision = binary('and', s, binary('sub', s, const(sw, 1)))
                y = cond(collision, self.unknown(w), y)
        elif op in ('bmux', 'demux'):
            count = binary('mul', s, const(32, w if op == 'bmux' else wa))
            y = binary('shr', a, count) if op == 'bmux' else binary('shl', f'{a}{w}a', count)
        elif op in ('shift', 'shiftx', 'shl', 'sshl', 'shr', 'sshr'):
            wide = max(w, wa)
            data = extend(a, sa and op != 'shiftx', wa, wide)
            kind = {'shift': 'shr', 'shiftx': 'shr', 'sshl': 'shl'}.get(op, op)
            y = shift(data, b, wb, wide, kind, sb)
            if op == 'shiftx':
                mask = shift(f'{wa}o{wide}a', b, wb, wide, kind, sb)
                fill = binary('and', f'{mask}{w}n0u', self.unknown(w))
                y = binary('or', y, fill)
        elif op in UNARY or op == 'reduce_bool':
            op = 'reduce_or' if op == 'reduce_bool' else op
            if op == 'neg':
                a = extend(a, sa, wa, w)
            if op == 'not':
                a = extend(a, sa, wa, w) + f'{w}n'
            y = f'{a}{UNARY.index(op)}u'
        elif op in BINARY:
            assert sa == sb
            target = max(w, wa, wb)
            a, b = extend(a, sa, wa, target), extend(b, sb, wb, target)
            if op == 'div' and sa:
                # Pfv's signed division rounds down. SV truncates toward
                # zero, implemented here by unsigned magnitudes and sign.
                def magnitude(x):
                    raw = f'{x}{target}n'
                    sign = f'{raw}{target-1},1r'
                    return sign, cond(sign, f'{raw}2u{target}n', raw)
                aneg, aa = magnitude(a)
                bneg, bb = magnitude(b)
                quot = binary('div', aa, bb)
                y = cond(binary('xor', aneg, bneg), f'{quot}2u', quot)
            else:
                y = binary(op, a, b)
            if op in ('div', 'mod'):
                y = cond(b, y, self.unknown(w))
        else:
            raise ValueError((name, cell['type'], par))
        return f'{y}{idx},{w}='

    def export(self, out):
        equations = []
        for key, cell in self.cells.items():
            result = self.cell(key, cell)
            if result:
                equations.append(result)
        assert self.written == set(self.memory.values())
        # Pfv resumes failed reads on a later iteration. Avoid the cost of
        # hundreds of iterations by emitting the combinational DAG in order.
        # Q and memory reads use the old state. Queue all edge writes last.
        dag = graphlib.TopologicalSorter()
        comb, ff = {}, []
        for eq in equations:
            match = re.search(r'(\d+),\d+([!#=])$', eq)
            assert match
            key = int(match[1])
            if match[2] == '=':
                comb[key] = eq
                dag.add(key, *map(int, re.findall(r'(\d+)v', eq)))
            else:
                ff.append(eq)
        dag.prepare()  # reject combinational cycles, even in unobserved state
        order = []
        depth = 0
        while dag.is_active():
            ready = dag.get_ready()
            order.extend(comb[k] for k in ready if k in comb)
            dag.done(*ready)
            depth += 1
        equations = order + ff
        assert len(equations) == len(comb) + len(ff)
        del dag, comb, order
        checker = collections.defaultdict(list)
        for kind, guard, pred, src, key in self.properties:
            match = re.search(r'CheckerWithAction\.sv:(\d+)\.', src or '')
            if match:
                assert kind == 'assert'
                checker[int(match[1])].append((guard, pred))
        if 'clk_cpu' in self.ports:
            lines = {n for n, line in enumerate(REF.read_text().splitlines(), 1)
                     if re.match(r'\s*assert\(', line)}
            assert len(lines) == 71 and set(checker) == lines, lines ^ set(checker)
            copies = 1 if 'huma_sel' in self.inputs else 8
            if copies == 1:
                assert self.widths[self.inputs['huma_sel']] == 3
            assert all(len(checker[n]) == copies for n in lines), {n: len(checker[n]) for n in lines}
        for name, port in (self.ports | self.observed).items():
            if port.get('direction') != 'input':
                self.output(name, port['bits'])
        output_rows = [f'{e}{k},{self.widths[k]}=' for k, e in self.outputs.values()]
        input_rows = [f'1,0c{k},{self.widths[k]}=' for k in self.inputs.values()]
        out.mkdir(parents=True, exist_ok=True)
        with (out / 'HumaCircuit.v').open('w') as f:
            def emit(text):
                print(text, file=f)
            emit('(* Generated by scripts/huma_convert.py. Do not edit. *)')
            emit('From Coq Require Import List ZArith PrimString.')
            emit('From HumaDut Require Import HumaRTLIL.')
            emit('Import ListNotations. Local Open Scope Z_scope.')
            for tag, rows in [('inputs', input_rows), ('outputs', output_rows), ('cells', equations)]:
                pages = []
                def flush():
                    key = f'{tag}_{len(pages)}'
                    pages.append(key)
                    assert len(buf) < 16000000
                    emit(f'Definition {key} := "{buf}"%pstring.')
                buf = ''
                for row in rows:
                    if len(buf) + len(row) > 32768 and buf:
                        flush()
                        buf = ''
                    buf += row + '\n'
                if buf:
                    flush()
                for n in range(0, len(pages), 64):
                    emit(f'Definition {tag}_part{n} := [' + ';'.join(pages[n:n+64]) + '].')
                parts = [f'{tag}_part{n}' for n in range(0, len(pages), 64)]
                if tag != 'cells':
                    emit(f'Definition {tag} := List.concat [' + ';'.join(parts) + '].')
                else:
                    # Independently check contiguous portions in parallel.
                    chunks = []
                    for i in range(8):
                        group = parts[len(parts)*i//8:len(parts)*(i+1)//8]
                        chunks.append(f'chunk{i}')
                        emit(f'Definition chunk{i} : list PrimString.string := List.concat [' +
                             ';'.join(group) + '].')
                    emit('Definition cells := ' + ' ++ '.join(chunks) + '.')
            emit(f"Definition clock_id := {self.inputs['clk']}.")
            emit(f"Definition reset_n_id := {self.inputs['rst_n']}.")
            if 'huma_sel' in self.inputs:
                emit(f"Definition selector_id := {self.inputs['huma_sel']}.")
            emit('Definition generated_module := packed_circuit clock_id inputs outputs cells.')
            for name, (idx, _) in self.outputs.items():
                if re.fullmatch(r'(?:u_core\.)?huma_[a-zA-Z0-9_]+', name):
                    emit(f"Definition id_{name.replace('.', '_')} := {idx}.")
            for flavor in ('assert', 'assume'):
                pairs = [f'({g},{p})' for kind, g, p, *_ in self.properties if kind == flavor]
                parts = []
                for n in range(0, len(pairs), 64):
                    parts.append(f'{flavor}_ports_{n}')
                    emit(f'Definition {parts[-1]} := [' + ';'.join(pairs[n:n+64]) + '].')
                emit(f'Definition {flavor}_ports : list (Z * Z) := List.concat [' + ';'.join(parts) + '].')
            emit('(* Grouped by source assertion. No assumption on slot order within a group. *)')
            emit('Definition checker_ports : list (list (Z * Z)) := [')
            emit(';\n'.join('[' + ';'.join(f'({g},{p})' for g,p in checker[n]) + ']'
                            for n in sorted(checker)) + '].')
        stats = dict(cells=collections.Counter(c['type'] for c in self.cells.values()),
                     dependency_levels=depth, clocked=len(ff),
                     input_count=len(input_rows), output_count=len(output_rows),
                     equations=len(equations), unknowns=self.unknowns, checks=len(self.properties))
        print(stats)
        manifest = dict(stats=stats, inputs={k: (i, self.widths[i]) for k, i in self.inputs.items()
                                             if not k.startswith('unknown_')},
                        outputs={k: (i, self.widths[i]) for k, (i, _) in self.outputs.items()},
                        properties=self.properties, memories=self.memory,
                        checker_lines=sorted(checker), circuit_sha256=digest(out/'HumaCircuit.v'))
        (out / 'HumaCircuit.json').write_text(json.dumps(manifest, indent=2) + '\n')
        (WORK / 'drivers.json').write_text(json.dumps(self.index))
        with (WORK / 'drivers.tsv').open('w') as trace:
            print('id', 'width', 'cell', 'name', 'src', sep='\t', file=trace)
            for k, cell in self.cells.items():
                if k in self.index:
                    i = self.index[k]
                elif cell['type'] == '$memwr_v2':
                    i = self.memory[cell['parameters']['MEMID'].removeprefix('\\')]
                else:
                    continue
                print(i, self.widths[i], cell['type'], k, cell['attributes'].get('src', ''),
                      sep='\t', file=trace)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--top', choices=['soc_top', 'core_top'], default='soc_top')
    parser.add_argument('--out', type=Path, default=DUT)
    parser.add_argument('--reuse-json', type=Path, help='development only, consume an existing elaboration')
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    if args.top == 'soc_top':
        assert re.search(r'AXI_SUBSYSTEM_FREQ_DIV\s*=\s*1;', (RTL / 'common/ttg_cfg_pkg.sv').read_text())
    data = args.reuse_json or WORK / 'netlist.json'
    if not args.reuse_json:
        files = sources(args.top == 'soc_top')
        pins = {str(f):digest(f) for f in [*files, *STAGE.glob('*.svh'),
                                          *Path('verification/rtl').glob('*.svh')]}
        (WORK/'pins.json').write_text(json.dumps(pins, indent=2))
        elaborate(args.top, files, data)
    print(f'Reading {data}', flush=True)
    design = json.loads(data.read_bytes())
    module, = design['modules'].values()
    assert module is design['modules'][args.top]
    print(f"Indexing {len(module['cells'])} cells", flush=True)
    graph = Netlist(module)
    print(f"Generating {len(graph.index)} drivers", flush=True)
    graph.export(args.out)
    if data == WORK / 'netlist.json':
        pins = json.loads((WORK/'pins.json').read_text())
        (args.out/'HumaSources.json').write_text(json.dumps(pins, indent=2, sort_keys=True) + '\n')
        changed = [k for k,v in pins.items() if digest(Path(k)) != v]
        if changed:
            raise RuntimeError(f'Sources changed during synthesis: {changed}')


if __name__ == '__main__':
    main()
