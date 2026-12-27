# RV32 屏障断言 12–16

[HumaFence.v](HumaFence.v) 的 `fence_guards` 使用来自 Sv32 版 `CheckerWithAction` 的实际断言表达式，以及 `items_8` 中第 37 条和 `items_10` 中第 55 条赋值（从零计数）。定理以 `fence_contract` 为条件。没有限制 VPN、ASID、FENCE 的 pred/succ、fm 或 SFENCE.VMA 的两个寄存器索引。

- 普通 FENCE 以 `ITYPE_FENCE`、已提交存储队列为空和无异常共同产生全 16 位顺序报告。12 检查这个报告包含参考要求的每一对顺序，包括 FENCE.TSO。该报告仍需配合对年轻访存和外部可见顺序的独立证明。
- 13 使用 `rob_bcast_fence_i`。14–16 使用 `rob_bcast_fence`。依据 `tlb_mmu_store.sv`，真实 SFENCE.VMA 使每个表项失效，并禁止同时重填。因此对所有 VA 和所有 ASID 均报告失效。D-TLB 直接接收广播，I-TLB 从 `core_back2front.sv` 读取打一拍的信号。此处断言比较提交动作，未证明后续缓存读取历史。
- [HumaFenceDecode.v](HumaFenceDecode.v) 的 `joined_fence_contract` 从 `RiscvTrans_Circuit` 的译码、有效位、取指和中断选择逻辑推出三类非零请求的编码条件。仍需真实的赋值稳定、端口对应、ROB 入口指令到提交窗口的对应、异常和广播协议。用 `Print Assumptions` 可检查两个定理的依赖。

## 局部 SAT 检查

用 `scripts/huma_rv32.sh` 提取 `b5a3b52`，在安装了 pyosys 0.72 的环境中运行 `python3.11 scripts/huma_fence_sat.py`。脚本接入原始 `idu_ctrl_decode`、`rob_core_cpt`、`rob_trap_ctrl` 和生成的 `RiscvTrans`。触发器输出均作为任意二值输入，所以检查覆盖任意单步组合状态，不能由覆盖见证推断该状态从复位可达。参考模型取 Bare、无中断、无取指访问异常。

`-verify` 检查合法编码译码、单独退休、等待已提交存储排空、中断例外和广播。随后每条 `-falsify` 都要求找到一个见证，Yosys 在该情形会打印 `model found: FAIL!`。请按脚本退出状态判断是否通过。

## 已知差异

- `0x0000200f` 触发 `idu_ctrl_decode.sv` 的 `funct3 != 1` 分支，DUT 给出普通 FENCE 且 `illegal_inst=0`，参考在 M 模式下报告非法指令（原因 2）。
- `0x12000073` 即 SFENCE.VMA x0,x0。DUT 的 IDU 本身没有特权和 TVM 输入。参考在 U 模式或 S 模式且 mstatus.TVM=1 时要求原因 2 并禁止翻译屏障。这是译码阶段的差异，最终是否有其他级别补充陷阱还需整核历史证明。屏障断言允许更强的动作，异常差异还应由 25 及 CSR、nextPC 断言检查。

整机条件证明 `FenceDenied.mismatch` 进一步给出了仲裁差异。合法轨迹上发生提交、未接收中断、参考接受取指且 SFENCE.VMA 权限不足时，若 ROB 类型为 12 且异常位为空，则参考报告同步陷阱而 DUT 未报告，`CsrIrq.arbitration` 不成立。尚未证明这些条件能从复位共同到达，不能据此判定整机存在可达反例。
