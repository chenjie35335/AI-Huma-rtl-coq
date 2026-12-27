"""Reconstruct the shared retirement mux DAG and its 31 row certificates."""
from pathlib import Path
import re

def emit(path, contents):
    # All 31 row certificates depend on the shared graph.
    if not path.exists() or path.read_text() != contents:
        path.write_text(contents)


root = Path('proof')
rows = {}
sv = Path('verification/dut/HumaCircuit.v').read_text()
for p in re.finditer(r'^Definition cells_(\d+) := "(.*?)"%pstring\.', sv, re.M | re.S):
    for n, r in enumerate(p[2].splitlines()):
        m = re.search(r'(\d+),(\d+)[!#=]$', r)
        rows[int(m[1])] = (int(p[1]), n, int(m[2]), r[:m.start()])

def pin(k):
    if not k:
        return 'blank'
    p,n,_,_=rows[k]
    return f'(P {k} {p} {n})'

def tap(k,lo=None):
    p,n,w,_=rows[k]
    off='None' if lo is None else f'(Some {lo})'
    return f'(Tap {k} {w} {off} {p} {n})'

def mux(k):
    s = rows[k][3]
    m = re.fullmatch(r'(\d+)v(.*?)(\d+v|31,0c\d+v63,32j|\d+,0c)\?',s)
    if not m:
        raise ValueError((k,s))
    def leaf(expr):
        if re.fullmatch(r'\d+,0c',expr):
            return 0
        if re.fullmatch(r'\d+v',expr):
            return int(expr[:-1])
        return expr
    a,b,c=m.groups()
    return int(a),leaf(b),leaf(c)

def value(v):
    if isinstance(v,int):
        return f'Wide {pin(v)}' if rows[v][2]==63 else f'Normal {tap(v)}'
    if (m:=re.fullmatch(r'31,0c(\d+)v(?:([0-9]+),32r)?63,32j',v)):
        return f'Normal {tap(int(m[1]),m[2])}'
    if (m:=re.fullmatch(r'(?:31|62|24|16),0c(\d+)v(?:(\d+),\d+r)?(?:63|32),(\d+)j',v)):
        return f'Narrow {m[3]} {tap(int(m[1]),m[2])}'
    if (m:=re.fullmatch(r'(\d+)v(\d+)v0,(\d+)r32,\d+j',v)):
        return f'Extend {m[3]} {tap(int(m[1]))} {tap(int(m[2]),0)}'
    raise ValueError(v)

def graph(end):
    code,bank,seen=[],[],{}
    gate=None
    def visit(a,b,c,w):
        nonlocal gate
        key=(a,b,c,w)
        if key in seen:
            return seen[key]
        aux=0
        if not a:
            assert b==0
            op='Hold'
        elif isinstance(b,str):
            raw=int(re.fullmatch(r'31,0c(\d+)v63,32j',b)[1])
            dep=visit(a,raw,c,32)
            b=raw
            op=f'(Promote {len(code)-dep-1})'
        elif a==225341:
            g,v,y=mux(b)
            h,aux,z=mux(c)
            t,_,old=mux(aux)
            assert g==h==98359 and z==old and (gate is None or gate==t)
            gate=t
            dep=visit(0,y,z,w) if not y else None
            if y:
                # An earlier data input is evaluated even when not written.
                # Find the paired address using the same mux tree.
                dep=visit(addrs[(y,z)],y,z,w)
            op=f'(Write ({value(v)}) {len(code)-dep-1})'
        else:
            g,x,y=mux(a)
            h,m,n=mux(b)
            t,l,r=mux(c)
            assert g==h==t
            u=visit(x,m,l,w)
            v=visit(y,n,r,w)
            op=f'(Branch {pin(g)} {len(code)-u-1} {len(code)-v-1})'
        seen[key]=len(code)
        code.append(f'Step {w} {pin(a)} {pin(b)} {op}')
        bank.append(f'Lane {pin(c)} {pin(aux)}')
        return seen[key]
    addrs={}
    def index(a,b,c):
        if (b,c) in addrs:
            assert addrs[(b,c)]==a
            return
        addrs[(b,c)]=a
        if a in (225341,0):
            return
        if isinstance(b,str):
            b=int(re.fullmatch(r'31,0c(\d+)v63,32j',b)[1])
        for args in list(zip(mux(a),mux(b),mux(c)))[1:]:
            index(*args)
    index(100712,99998,end)
    visit(100712,99998,end,63)
    return code[::-1],bank[::-1],gate

header="""From Coq Require Import List ZArith PeanoNat.
From Huma Require Import HumaDutBus HumaDutResult HumaDutResultGraph.
Import ListNotations Bus Result Graph.
Local Open Scope Z_scope.
"""
def table(name,items):
    return 'Definition '+name+' := [\n  '+';\n  '.join(items)+'].\n'
target = root
ids = dict((int(i),int(k)) for i,k in re.findall(r'\| (\d+) => (\d+)',(root/'HumaDutWbSelect.v').read_text().split('Section Selector.')[0]))
code0,_,_ = graph(ids[1])
emit(target / 'HumaDutResultCommon.v', header+table('program',code0)+"""
Lemma program_checked : shared program /\\ terminal (get 0 program).
Proof. vm_compute. repeat first [apply conj | left;reflexivity | right;reflexivity | reflexivity | apply Nat.leb_le;reflexivity | constructor | discriminate]. Qed.
""")
for i in range(1,32):
    code,bank,g = graph(ids[i])
    assert code==code0
    # Select the pages referenced by the bank and its gate. Unselected pages
    # still use the original row lookup proved equivalent by ResultCheck.
    data = table(f'bank{i}', bank)
    pages = {int(p) for p in re.findall(r'\(P \d+ (\d+) ', data + pin(g))}
    bits = ['true' if p in pages else 'false' for p in range(max(pages)+1)]
    mask = ';\n    '.join(';'.join(bits[n:n+16]) for n in range(0, len(bits), 16))
    emit(target / f'HumaDutResultRow{i}.v', header+'From Huma Require Import HumaDutResultCommon HumaDutResultCheck.\n'+data+f"""
Lemma row{i} : verified {i} {pin(g)} program bank{i}.
Proof. apply (ResultCheck.cert [
    {mask}]).
  vm_compute. reflexivity. Qed.
""")

# The final proof only enumerates the destination index. All mux, data,
# width and next-state equations are checked inside Rocq.
imports = '\n'.join('From Huma Require Import '+ ' '.join(
    f'HumaDutResultRow{i}' for i in range(first, min(first+4,32)))+'.'
    for first in range(1,32,4))
proof = """From Coq Require Import List ZArith Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutResultGraph
  HumaDutResultCommon HumaDutWbSelect.
""" + imports + """
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Module RefBank.
Lemma certificate i : 0<i<32 ->
  exists gate ls, Graph.verified i gate program ls.
Proof.
  intro R. replace i with (Z.of_nat (Z.to_nat i)) by lia.
  assert (N : (0 < Z.to_nat i < 32)%nat) by lia.
  revert N. generalize (Z.to_nat i). intro n. destruct n;[lia|].
""" + ''.join(f'  destruct n;[intros;do 2 eexists;exact row{i}|].\n' for i in range(1,32)) + """  lia.
Qed.
Theorem on_trace start env snapshots k i y :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  DutTrace.signal st 100712 5 i -> DutTrace.signal st 99998 63 y ->
  i <> 0 -> DutTrace.signal st (WbSelect.next_id i) 32 (y mod 2^32).
Proof.
  intros L st A Y N. pose proof (proj1 A) as R. change (0 <= i < 32) in R.
  destruct (certificate i ltac:(lia)) as [gate [ls C]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (Graph.bank d st H i gate ltac:(lia) (proj1 C) program ls
    (proj1 program_checked) (proj2 program_checked) C y A Y).
Qed.
End RefBank.
Print Assumptions RefBank.on_trace.
"""
emit(target / 'HumaDutRefBank.v', proof)
