# Joined RV32 SoC in VerilRocq

Run from the project root with the pinned RV32 tree and checker available.

```sh
scripts/huma_rv32.sh
python3.11 -m pip install --target build/huma_deps pyosys==0.72 pyslang==12.1.0
PYTHONPATH=build/huma_deps python3.11 scripts/huma_lint.py
python3.11 scripts/huma_convert.py >build/huma_convert.log 2>&1
python3.11 scripts/huma_convert_test.py
python3.11 scripts/huma_selector.py --sources
scripts/huma_prove.sh validate
```

The full conversion takes several minutes and writes a multi-GB intermediate under
`build/huma_dut/`. Do not use Python's `-O` flag, which disables generator checks.
The default target is `soc_top` from `scripts/huma_join.py`. The optional
`--top core_top` is only for debugging an uninstrumented core. Use a separate
`--out` directory for experiments. The shared checker takes one unconstrained
three-bit slot index at every sample. It is outside the state update path of
the original design. Each inter-clock interval is a CPU cycle because
`ttg_cfg_pkg.AXI_SUBSYSTEM_FREQ_DIV = 1` and the testbench raises both clocks
on tick zero. The converter rejects other divider settings and non-positive
edge FFs. It enables `TTG_EBREAK_TRAP`, `HUMA_WALK`, `HUMA_PC_CONTINUITY`
and Slang's synthesis mode. The source assertion list is checked against all
71 checker locations.

## Selector isolation

Run `python3.11 scripts/huma_selector.py` on the published files or add
`--sources` after staging the RTL and conversion inputs. The script checks
the circuit digest, emitted page order, dependency order, assertion mapping,
and the combinational fanout from `selector_id`. All 362,161 equations are
scanned. None of the 39,421 register and RAM updates, including write
addresses, depends on the selector. Exactly the first 71 assertion cones
depend on it. The only other affected output is the probe of the selector
itself. This structural test is separate from the Rocq proof over legal
traces with a freely chosen selector.

The joined RTL lint emits seven warnings. Six outputs of `back_top` are
unconnected at the original core boundary (the SSTATUS view, two FTQ
response indicators, `out_no_mispred`, and the two predecode handshake
outputs). The CSR observation reads the MSTATUS register and next value
directly. The other warning concerns the arithmetic shift by 38 in
`tlb_mmu_pkg.va_canonical`. For RV32 this sign-fills the entire word,
so the all-zero or all-one test is true for every two-state address.

## Conversion boundary

The general VerilRocq SV preprocessor in verilrocq-lab cannot specialize the
unpacked parameter arrays of this design. This backend elaborates packages,
types, generate loops and hierarchical observations with Slang in Pyosys.
The resulting word-level cells are translated into native `Pfv.Lang.Syntax`
expressions and a `VModuleDecl`. The decoder in `HumaRTLIL.v` is a Gallina
constructor for that syntax. Evaluation and least fixed points use VerilRocq
itself. No RTL-to-AST equivalence theorem is claimed. The front end, its
optimizations and the following source adaptations are trusted.

* `bpu_mem` uses one packed vector with entry i at `E*i +: E` for E equal to
  the original element width. This avoids a separate write port for every
  reset assignment. The sequence of enabled writes still gives later ports
  priority. `bpu_ub_tab` has one unpacked array per generate way, avoiding
  6,272 false multiple drivers caused by lowering dynamic set writes across
  the original second dimension.
* Five `axi_llc_tables` arrays are marked for memory inference and translated
  as 4,096-element VerilRocq arrays with asynchronous reads and synchronous
  masked writes. The other arrays use word-level logic. The generator checks
  all three adapted file hashes, the clock, depth, initialization attributes
  and writer count. Initial LLC valid bits are unconstrained in the proof
  relation, whereas the upstream testbench uses zero initialization.
* Unselected FU case arms reference out-of-range elements for other unit kinds.
  The Slang invocation disables its index-out-of-bounds diagnostic. This is
  a two-state model. Each surviving unknown literal occurrence, divide-by-zero
  result, out-of-range indexed-select fill and simultaneous priority-mux
  selection can contribute fresh arbitrary bits. These additional inputs
  overapproximate two-state choices. No four-state equivalence is claimed.
* Inputs and cell outputs are canonical unsigned bit patterns. Signed operations
  receive explicit signed operands, signed division uses unsigned magnitudes
  with the quotient sign restored, and all outputs are masked to their width.
  Concatenations use shifts and OR because Pfv's array constructor is not a
  packed scalar. `proof/HumaDutOperators.v` exercises directed cases via
  `Pfv.evalExpr`. It does not establish universal correctness of lowering.

## Tracing and proofs

`HumaSources.json` records hashes of elaboration inputs, including staged
SV. `HumaCircuit.json` records the circuit hash, concrete names, IDs, widths,
LLC IDs, check enables, predicates and SV locations. `build/huma_dut/drivers.tsv`
maps every internal driver ID to its cell type, name and source. Look up the
name in `build/huma_dut/netlist.json` to recover its bit connections and the
corresponding net aliases. Every output wire has a unique driver or comes
from an input. The generator rejects combinational cycles, then emits the
combinational equations in topological order before the deferred FF writes.

Use `scripts/huma_cone.py --checker 69 --depth 2` to locate the register
write-data guard, comparator and operands. The printed page and zero-based
position identify an equation in `RV.decode`. To trace a named output,
use `scripts/huma_cone.py --signal u_core.huma_store_mask`. Use `--id`
for an internal node and `--through-registers` to cross a clock boundary.
The optional cell and source annotations require the matching local
`drivers.tsv` from the same generation.

`HumaCircuit.v` stores independently decodable primitive strings. Each line
is a postfix expression with decimal operands. For example `10v11v0b12,32=`
constructs a 32-bit assignment of the sum of signals 10 and 11 to signal 12.
`!` queues a nonblocking edge write and `#` writes an array element. The
operators `v c o r s n a u b j ? @` respectively denote signal, literal,
all ones, range, signed view, normalization, cast, unary, binary, packed
join, conditional, and array read. The generator and decoder share numbered
operator lists. The input pages use dummy expression payloads whose only
purpose is to carry names and widths.

`HumaDutPages0.v` through `HumaDutPages7.v` check sublists in parallel.
`HumaDutDecode.v` and `HumaDutAudit.v` establish that the full native module
decodes and each original check appears in the assertion list.
`HumaDutTrace.v` defines the reset-low initial sample, typed states,
VerilRocq least-fixed-point cycles, state update, and guarded assertions
on the pre-edge state. It proves a prefix induction rule and a conditional
lifting theorem. Its `DutTrace.all_assertions` remains an obligation.
Inhabitation, preservation of the joint architectural relation, and actual
assertion discharge require additional proofs.
