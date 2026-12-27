# RV32 GPR observation and proof boundary

The target is the RV32 source extracted by `scripts/huma_rv32.sh`. The root
checkout's default PRF and tag widths differ. Run `scripts/huma_gpr_test.sh`
to exercise the RV32 monitor against the actual INT RAT, commit filter and
PRF. The fixture drives the PRF write ports and commit ports directly. Its
negative test overwrites a live mapping without a commit and expects
`huma_gpr_consistent` to fall.

## State and sampling

* `verification/rtl/huma_gpr.svh` belongs inside `core_top`. The adapter
  captures the INT RAT commit inputs at the same rising edge that changes
  `arch_q`. It uses neither speculative RAT entries nor free-list returns.
  `ren_commit_filter` rejects invalid slots, disabled destinations, instruction,
  load or store page faults, illegal instructions, ECALL and interrupts.
  `ren_core` additionally filters FP destinations. An eliminated move still
  updates the mapping.
* `huma_gpr_before[r]` is the old architectural value. Each slot reads new
  data from the PRF **after** the edge, matching `tb/soc/soc_tb.cpp`'s
  delayed `fm_flush`. Tag zero supplies zero as in `prf_bypass`.
  `huma_gpr_after[k][r]` includes slots 0 through k in program order.
  `huma_gpr_arch[r]` reads the actual current architectural mapping and PRF.
  `huma_gpr_consistent` compares that bank with the last prefix, including
  registers absent from this commit group.
* Six-bit destinations are checked before truncation. Index 32 is the
  RV32 pseudo-destination and cannot alias x0. Slot k reads the bank before
  k, including earlier writes in the same group. A later write to the same
  destination replaces an earlier one only in its own and later prefixes.

## Proof dependencies

1. `LatestVisibleWrite.v` is an unchanged copy of
   `processor-isa-proof/assets/shared-history/LatestVisibleWrite.v`.
   `HumaGpr.v` uses newest-first lists for the reversed hit vector.
   `consistent_iff` isolates exactly the old mappings whose **values** must
   survive the edge. A simultaneous writeback to a retiring destination
   does not require an old-value stability hypothesis.
2. `scripts/huma_gpr_select.sh` generates `verification/gpr/` from the RV32
   `ttg_first_set.sv` with its default eight-bit input. Use
   `-Q verification/gpr HumaGprSelect`. `HumaGprSelect.selector_cycle` proves
   existence and uniqueness under VerilRocq's least-fixed-point relation
   for all 256 reversed hit masks. `selector_latest` connects the actual
   selector outputs to the algebraic AND-OR mux and symbolic physical tags.
   The surrounding RAT, mux, PRF, and monitor equations still require a
   generated full-DUT trace embedding.
3. `HumaGprChecker.v` checks the actual assignment shapes and evaluates
   the 32-way next-register mux, write enables and guards on the generated
   checker. `HumaSelectedChecker.selected_sample_bridge` uses the shared
   observer proof to select an assertion while allowing other results to
   be false. The monitor must be defined as required by `generated_sample`.
4. `HumaGprEndpoint.writeback_refinement` concludes properties 67–70
   (enable, address, data and indexed reference next-state data). This is a
   conditional endpoint. It takes the actual generated sample
   and `wb_contract`. The sample implies settling of the checker nets. The latter exposes the pin bindings,
   per-architectural-register destination effect, data result at the current
   prefix and reference commit/next-value correspondence. Proving these
   premises for all reachable DUT and reference executions remains necessary.
   `trap_writeback` and `nonwriter_writeback` drop data and destination-effect
   premises when the respective trap or no-write conditions hold.
5. `HumaWbBank.reporting_contract` constructs the reference register bank,
   address, exception and data directly from a generated child sample.
   It verifies the output connections and widths of all 32 rows. For an
   active slot, `HumaJoint.LaneContract` now requires `retirement`, which
   still includes the DUT slot mapping, the architectural destination
   effect and, if a write occurs, correspondence of the selected row to
   both the DUT bank after this slot and the reference commit value.

## Full-DUT source reads in Rocq 9

`HumaDutReadTrace.ReadTrace.on_trace` proves checker groups 62 through
66 over the generated whole-machine trace. It requires equality of the
selected ROB instruction and the fetched word when the slot is active
and the reference accepts the fetch. This equality remains a separate
instruction-history obligation. The two x0 groups, 62 and 64, also have
the independent theorem `HumaDutRead.DutRead.x0` with just trace legality.

* `HumaDutReadBank`, `HumaDutReadPort` and `HumaDutReadLanes` certify both
  read muxes for each of the eight lanes. The two ports share the same
  ordered list of 32 physical words. Their index controls and fallback
  branches are evaluated from instruction bits 19–15 and 24–20.
* `HumaDutReadZero` follows the x0 register across the previous clock
  edge and all seven possible preceding bypasses. A bypass requires a
  nonzero six-bit destination below 32. Its low five bits therefore
  cannot select x0. Reset covers the initial sample.
* `HumaDutReadTree`, `HumaDutReadTree15`, `HumaDutReadTree20` and
  `HumaDutReadRoute` check the reference enable and address equations,
  including the extra CSR and SFENCE.VMA conditions. They prove that
  each asserted read uses the corresponding field in the fetched word.
  `HumaDutReadGuard` extracts the premises from each physical guard.
  Equal reference addresses then select the same bank entry on the DUT.

These results concern the monitor's architectural source values.
The correspondence with physical operands delivered to the execution
units remains a separate obligation.

`HumaDutRs2.Rs2.on_trace` connects this read proof to store data.
For an active slot with a matching instruction and an enabled store,
SB, SH and SW assert the second read enable and select the instruction's
rs2 field. The proof follows the checker overrides for all 31 writable
rows and the literal zero for x0. The reference's store operand therefore
equals the DUT monitor's rs2 value before narrowing to the transfer width.
The value actually sent to the store queue still needs to match that
operand at the selected width.

## Physical destination value

`HumaDutPrf.Prf.capture` follows each of the eight retirement ports
across a rising edge. If reset was asserted it proves a zero result.
Otherwise, `Prf.on_trace` identifies the seven-bit physical tag as
bits 101–95 of the preceding ROB row. A zero tag returns zero. All
other tags index the 128 current PRF words in `PrfBank.contents`,
including updates captured on that edge. `PrfPort.controls` proves
that both fallback branches are unreachable for every seven-bit tag,
independently of the values on the fallback inputs. Correctness of the
result stored at that physical tag still needs a producer invariant.

### Physical register writes

The four PrfBlock modules check all 128 rows against the generated
equations. Each block proves that its row order agrees with the read
tree. PrfUpdate.contents proves the non-reset transition, including
the old value on a disabled write. PrfHistory.edge also handles reset.
For any legal trace ending at report cycle j+1, PrfHistory.on_trace
recovers the selected data from a newest-first replay through cycle j.
PrfWriter.exact_value gives an equivalent witness for a nonzero tag.
There is a write or reset producing the requested value and all newer
cycles hold the register. The initial reset guarantees that this
witness exists even for a register with no producer. The write-enable
and data pins here are the per-register outputs of prf_write_arb.

### Immediate and link values

UStep.equivalent reduces the writeback data condition for LUI, AUIPC,
JAL and JALR. UValue.value_on_bus checks 32-bit wrapping, and UStep
uses pc_ff to connect the PC to the preceding FTQ sample of the same
lane. The normal-path proof uses agreement on the instruction and
trap arbitration. The producer invariant still has to relate that
value to the selected physical register write.

## RV32I ALU comparison against RiscvTrans

Run `JOBS=12 python3.11 scripts/huma_alu_sat.py` after generating the RV32
source tree and reference SV and installing pyosys in `build/huma_deps`.
Optional mnemonic arguments select a subset for debugging. The 21 default
cases are ADD/SUB, SLL/SRL/SRA, SLT/SLTU, XOR/OR/AND, the nine OP-IMM
forms, LUI and AUIPC. Each miter in `build/huma-alu-proof/` specializes
the fixed opcode and function bits before synthesis, leaving all remaining
instruction fields, the word-aligned PC and the 31 writable registers
symbolic. The reference runs in M, S or U mode with bare addressing,
valid fault-free instruction fetch, no interrupts and other inputs zero.
Both operands index the same bank, so equal source indices agree. The
additional x0 row reads zero and every case checks all 32 next-state rows.

The DUT cone uses `idu_decoder`, `dis_classify`, `dispatch_decompose` and
`alu`. Eligibility for eliminating an ADDI move comes from
`ren_pkg::ren_is_move_shape`. A free bit represents the remaining rename
checks, covering both veto and elimination. An eliminated move receives
the architectural source value. The check compares source use and indices,
issue routing, completion, destination enable/index/data, all next GPRs,
sequential next PC, privilege preservation and absence of exceptions or
memory operations. `sat -verify` checks the universal result. Separate SAT
queries require witnesses for nonzero results written to nonzero rd and
for rd=x0 on every opcode, rs1=x0 on R/I forms, rs2=x0 and identical
nonzero source registers on R forms, and both ADDI move paths. The full
suite requires 83 witnesses, with model values recorded per mnemonic.

This two-state combinational check supplies pre-slot architectural data
at execution. It leaves open the actual physical source/tag correspondence,
ROB completion and writeback timing, the reference checker embedding, and
the Rocq proof of those trace obligations.

## Whole-circuit retirement proof

Run `python3 scripts/huma_result.py` from the repository root after changing
the netlist or the writeback selector. It recovers a shared graph of 105
entries and a certificate for each nonzero architectural register.
Unchanged certificates keep their timestamps. The Rocq proofs in
`HumaDutResultGraph.v` and `HumaDutRefBank.v` check these tables against
the generated equations, including casts and low slices. For a nonzero
reference destination, the selected post-state row contains the low 32
bits of the reference result. This removes a separate post-state premise
from the retirement theorem.

`HumaDutRobWrite.v` and `HumaDutWritePath.v` connect this result to the ROB
mask, the physical register read and the selected instruction. The normal
case still needs the correspondence between the ROB destination and the
decoded destination, and between the PRF value and the selected payload
for nonzero writes. See `Upstream.on_trace` for the joint contract and
`TrapEffects.on_trace` for the independent trap case.

## Independent checker assertions

`GprTrace.on_trace` covers assertions 62–70 without any store, next-PC or
CSR post-state contract. For 67 and 68, `GprAddr.on_trace` uses the FTQ
instruction and reference writeback selector directly. It requires only
the effective ROB write enable for 67 or the low five ROB destination bits
on a nonzero reference write for 68. Neither proof needs a data witness.

For data, `PrfStep.equivalent` uses `ArbHistory.produces`. The 32
`HumaDutArbRows` shards check all 128 rows against 18 writeback lanes.
Matching values combine by bitwise OR, so simultaneous matches are allowed.
Eight lanes have constant zero tags. For nonzero tags, `ArbIssue.on_trace`
reduces the other ten lanes to latched tags and data with valid, destination
enable, flush and branch dependency checks. A write at cycle k greater
than zero uses execution signals from cycle k−1 and reset at k. The witness
must exclude all later writes through the retirement source cycle. Linking
that witness to the correct producer across tag reuse remains open.

`GprSplit.on_trace` selects the relevant obligations per assertion.
`GprData.on_trace` uses the FTQ word, captured PC, reference write selector
and execution history. It covers both 69 and 70 even without the conditions
of 67 and 68. On a reference write, `GprData.selected_value` proves that
the selected result exists, and `RefBank.on_trace` connects its low 32
bits to the register selected in the next reference state.

`ArbExec.routes_checked` verifies four load paths and six integer paths.
The latter read bits 152–146 (physical tag) and 191–160 (result) of a
193-bit winner. `ArbInteger.exact_select` proves that only integer port
zero can substitute CSR read data. `ArbResults.bus` recovers all matching
results. `ArbReplay.exact_value` allows an exact forward replay in place
of an existential latest-write witness. The separate sufficient criterion
in `ArbProducer` permits simultaneous matching values that agree, and
permits any later re-writes of the same value.

## 整机网表上的补充证明

[GprCommit.equivalent](HumaDutGprCommit.v) 合并 67–70 的目的与写数据条件。写 x0 时无需值对应。[GprRead.on_trace](HumaDutGprRead.v) 单独处理 63、65、66。状态诊断 112 的 [StateNext.on_trace](HumaDutStateNext.v) 精确暴露 x1–x31 的回放差异，尚需证明这些差异不可达。

[GprFault.rejected](HumaDutGprFault.v) 在参考取指未被接受时直接证明 62–66 和 68–70。67 在提交事件上还要求 ROB 不写目的寄存器。[GprPacket.reduce](HumaDutGprPacket.v) 从同一分派包取指令与目的字段，将非零目的的写回对应降到 ROB 记录与获胜写口。仍需证明标签归属、值计算及期间写入约束。[StateNextAge.on_trace](HumaDutStateNextAge.v) 将 112 的残余条件细化到无提交命中时，仍被架构寄存器引用的非零标签上是否发生改变旧值的写回。多路结果按真实按位或合并。

### 退休断言与写回数据的分界

[GprNoRd.all](HumaDutGprNoRd.v) 证明 Store 和 Branch 的 62–70 项。事件上要求取指的低七位操作码为 35 或 99，且分派指令等于取指记录。禁写来自 [GprPermit.no_write](HumaDutGprPermit.v) 对译码与流水线的证明。

[GprArithmetic.all](HumaDutGprArithmetic.v) 处理 [GprPositiveLookup.legal](HumaDutGprPositiveLookup.v) 指定的 OP、OP-IMM、LUI、AUIPC 编码，包括 RV32M。非中断退休要求 DUT 无同步陷阱、参考不陷入、指令被接受、分派包编码成立并满足指令匹配。62–68 项不要求写回数据相等。69–70 项在 rd 为零时也不需要数据前提。对其余 rd，仍需将 UValue.write 与 ExLoadReplay.read 联系起来。

[GprPositive.reduce](HumaDutGprPositive.v) 给出写回契约和这一数据前提的等价性。[StqFastTypeRetire.clean](HumaDutStqFastTypeRetire.v) 由普通退休推出 ROB 无异常。[StqFastTypePf.clean](HumaDutStqFastTypePf.v) 从 ROB 无异常推出分派包第 8 位清零。证明不假设另一个独立的取指页错信号。

## Arithmetic retirement and checks 69–70

[ArithmeticRoute.total](HumaDutArithmeticRoute.v) selects the matching producer family from the opcode, funct3 and funct7 of each legal arithmetic instruction. The proof splits the eight funct3 values and permits all immediate high bits where required. [ArithmeticMask.derive](HumaDutArithmeticMask.v) derives the pending writeback bit for register shifts and comparisons from dispatch history.

[ArithmeticProducer.checker](HumaDutArithmeticProducer.v) uses execution history when rd is nonzero. The alternatives cover LUI and AUIPC through [UpperExecution](HumaDutUpperExecution.v), ADDI through [AddProducer](HumaDutAddProducer.v), ADD, SUB, AND, XOR and OR through [GprIqDispatch](HumaDutGprIqDispatch.v), multiplication through lanes 0 and 2, and division through either divider interface. [AddImmediate.extended](HumaDutAddImmediate.v) connects the 12-bit and 32-bit reference multiplexers to the sign extension of bits 31–20 for ADDI, XORI, ORI, ANDI, SLTI, SLTIU, SLLI, SRLI and SRAI.

[LogicProducer.value](HumaDutLogicProducer.v) covers XORI, ORI and ANDI. [CompareReg.value](HumaDutCompareReg.v) and [CompareImm.value](HumaDutCompareImm.v) cover SLT, SLTU, SLTI and SLTIU. SLTIU compares unsigned operands after sign extension. All seven proofs select the reference result from the generated decoder and check all six integer execution paths. The compare proofs require the actual second operand to equal the specified operand. The logic-immediate proofs additionally check that the immediate selector is set. Both use the latest matching write, including simultaneous producers.

[ShiftProducer.value](HumaDutShiftProducer.v) covers SLL, SRL, SRA, SLLI, SRLI and SRAI. The immediate count comes from instruction bits 24–20. The register count uses the low five bits of the second operand. [ShiftExecution](HumaDutShiftExecution.v) connects all six lanes to writeback. The lane proofs check the bit order on both sides of the 64-bit right shifter, including reversal for left shifts and sign fill for arithmetic right shifts.

For ADD, SUB, AND, XOR and OR, the dispatch proof derives the port bounds and queue selection from the circuit. It still needs the physical destination masks, preservation of the selected entry and a valid issue event.

These paths require evidence about operand delivery, execution controls and the history of matching writes. The fallback in [CheckerOnly.ordinary](HumaDutCheckerOnly.v) requires a separate value equality when delivery evidence is unavailable. An rd of zero discharges the producer implication directly.

### Eliminated ADDI moves

[ArithmeticRoute.delivery](HumaDutArithmeticRoute.v) uses [MoveRoute.needed](HumaDutMoveRoute.v) to select the ADDI producer from bit 132 of the dispatched packet. When it is set, [MoveHistory.derive](HumaDutMoveHistory.v) follows the last accepted rename event through stalls and checks the integer destination path, including the suppression bit. [MoveFlow.decoded_ok](HumaDutMoveFlow.v) establishes the first source index from the instruction bits and fetch fault history. [MoveSample.lookup](HumaDutMoveSample.v) checks all eight 33-entry muxes and the latches that capture both the source number and speculative map.

[Rs1Rows.read](HumaDutRs1Rows.v) checks all 31 writable rows on the reference side. If both sources select the same row, both values come from the same pre-slot register bank. The zero index returns zero. [AddMove.operand](HumaDutAddMove.v) relates this value to the old architectural tag or the most recent earlier write in the same retirement group. [MoveProtected.stable](HumaDutMoveProtected.v) uses the ROB ownership invariant to exclude writes to an old mapping during the retirement edge. The earlier-slot case already samples after that edge.

[SpecTimeline.replay](HumaDutSpecTimeline.v) reconstructs the speculative map for x0 through x31. [SpecBank.normal](HumaDutSpecBank.v) checks the eight request gates, reverse priority, one-hot masking and merge for all 33 hardware rows. [SpecSwitch.select](HumaDutSpecSwitch.v) gives reset priority over flush, flush over checkpoint restore, and restore over allocation. A flush selects the new architectural map. The x0 case uses the actual flush slice.

[SpecLink.sound](HumaDutSpecLink.v) handles earlier writes within the same retirement group. The remaining correspondence relates the last speculative grant to the ROB allocation and rename slot of the latest earlier writer. The selected tag is then derived even when that writer was itself an eliminated move. For a source written in a previous group, [SpecPrior.sound](HumaDutSpecPrior.v) relates the most recent committed writer to a rename event, or uses a common reset or flush followed by no intervening write. On misprediction, [SpecCheckpoint.restore](HumaDutSpecCheckpoint.v) traces the selected 238-bit record through the 32 checkpoint registers. It requires the last saved payload to have the correct tag slice and no intervening replacement or reset. The zero register has a separate inductive proof. Recovery history and the local ROB allocation and writeback conditions in `MoveProtected.discipline` remain explicit.

### Zero register and ADDI execution

[MoveFacts.row](HumaDutMoveFacts.v) traces the elimination marker through the last allocation of each ROB row. For a fault-free OP-IMM packet, elimination implies a nonzero source register, zero immediate and funct3 equal to zero. [MoveShape.forced](HumaDutMoveShape.v) follows the eight physical enable paths. [MoveImmediate.fields](HumaDutMoveImmediate.v) checks the instruction type and the I-format immediate selected by the decode vector. [MoveRoute.mask](HumaDutMoveRoute.v) derives the expected completion bit on the regular ADDI path from type 3 and the clear elimination bit.

[MoveRoute.regular_mask](HumaDutMoveRoute.v) excludes elimination for the eight OP-IMM instructions with nonzero funct3. [MoveUpperFacts.sent](HumaDutMoveUpperFacts.v) proves that AUIPC disables the first source and LUI selects x0, so both retain their completion bit. Together with the OP proofs, these lemmas remove the separate wait-bit premise from the 21 RV32I arithmetic cases in `ArithmeticRoute.needed`. The execution and operand predicates still apply.

[OriginTag.physical](HumaDutOriginTag.v) proves that the seven physical destination bits in each retirement slot equal bits 167–161 of the original packet. It covers reset, row replacement and retention. [ArithmeticRoute.origin](HumaDutArithmeticRoute.v) uses this invariant for integer, multiplication and division producers, and uses redirect history for eliminated ADDI. In `CheckerOnly.ordinary`, the producer route requires a separate origin condition only for rd equal to zero. The alternative that supplies the result value directly still requires the origin condition.

The RTL in `ren_pkg.sv` excludes x0 from move elimination. A theorem assuming both elimination and a zero source would therefore be vacuous. [SpecZeroMove.no_elimination](HumaDutSpecZeroMove.v) proves that the marker is clear for every ADDI from x0 under the ordinary arithmetic retirement conditions. Its `priority` theorem uses the regular adder for checks 17–24 and 62–70. It still requires a nonzero physical destination, the writeback gates and the selected execution operands.

[SpecZeroTrace.maintained](HumaDutSpecZeroTrace.v) proves that after the first edge the speculative x0 tag and the low seven bits of all 32 checkpoint registers are zero. [SpecSaveData.payload_zero](HumaDutSpecSaveData.v) checks all eight masked 238-bit inputs of every checkpoint. The induction covers stalls, checkpoint writes, flushes and misprediction recovery. [SpecZeroTrace.invariant](HumaDutSpecZeroTrace.v) needs only a legal trace. This map invariant is independent of whether an instruction is eligible for elimination.
