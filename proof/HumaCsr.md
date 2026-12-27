# RV32 CSR、特权与事件

DUT 为 `rv32-legacy` 的 `b5a3b52`。下文中 `rob/`、`csr/` 和文件名所指的 RTL 位于 `build/rv32/rtl/backend/`。
参考模型见 [生成说明](../verification/reference/README.md)。

## 提交时序

- `rob/rob_trap_ctrl.sv` 的 `flush_act` 要求 `single_commit`。只有这一拍的优先选择器能产生 CSR 提交、xRET、异常和中断广播。中断会抢占 CSR 提交。CSR 写缓冲在执行期锁存操作数，写使能取 `rob2csr_commit && we_q`。
- `verification/rtl/huma_csr.svh` 在时钟沿前读 `regs`、`privilege_q` 和 `regs_d`、`privilege_d`。非复位时，关闭写使能的 D 输入保持原值。多提交场景中，`FPRF_NUM=0`，组内普通指令不改变 CSR。最后一个有效槽还会看到同拍外设注入。复位后的首个报告需要另外检查有效信号。
- `rob_bcast_exception` 包含已响应的 IRQ，`rob2csr_interrupt_resp` 对应实际中断，`trap_taken` 独立观测 CSR 侧是否接收了陷阱。三者都来自 DUT。
- `mip` 中 1、5、9 位接到参考软件位，3、7、11 位接到 `irqLines`。二者合并恰好还原当前使能判断所读的挂起位。不能直接用外设新输入替代已寄存的中断状态。

## 证据与范围

`HumaCsr.v` 证明任意掩码下的 RMW 和可见性条件、SIE/SIP 动态委托、D 端采样、MIP 投影和 IRQ 优先级冲突的精确条件。`HumaCsrChecker.v` 从生成的 `RiscvTrans_Circuit.items_127` 经 `evalExpr` 展开中断组合逻辑。给定第 11 至 35 项赋值稳定且输入与观察相符，`generated_irq` 计算参考中断号，`irq_code_match` 在 `irq_domain` 内证明它等于旧核仲裁方程的结果，包含模式门控、委托、六路优先选择和零中断。整机证明已单独核对这条路径和 MIDELEG 可达状态。

`HumaCsrBank.csr_guards` 覆盖原检查器编号 25 到 61。表中 35 个 mode/CSR 比较含三个重复的别名。证明校验了字段名、保护条件与真实观察表达式的对应。它仍要求实际执行满足 `csr_contract`，包括来源、同步异常分类以及每字段的后态方程。`Modify` 的掩码和数据需要从指令或硬件事件确定，存在性本身不能替代指令语义证明。

在项目根目录使用 pyosys 0.72 和 Verilator，可重跑独立硬件检查。

```sh
scripts/huma_rv32.sh
scripts/huma_csr_test.sh
scripts/huma_csr_residual.sh
python3.11 scripts/huma_csr_sat.py
printf '%s\n' 100 104 105 140 141 142 143 144 180 300 301 302 303 304 305 340 341 342 343 344 |
  xargs -P 8 -n 1 python3.11 scripts/huma_csr_sat.py --addr
```

SAT 的 `-falsify` 刻意尝试证伪“保护条件恒为零”，出现 `model found: FAIL!` 代表获得见证。实际性质用 `-verify`，必须返回 `no model found: SUCCESS!`。所有检查是二态局部证明，不能推出 ROB 能产生这些输入。

1. 无参数时，任意初态、任意输入下比较 18 个寄存器和 mode 的 578 位跨沿采样与复位，检查 CSR 掩码合并、别名和外部注入，证明 MIE/MIP/MIDELEG 的位域保持。写掩码检查以实际陷阱写端口为输入。
2. 同时接入 `RiscvTrans`，检查 M/S 中断、ECALL 入 M/S、MRET/SRET 的所有参考 CSR 输出、模式、异常与下一 PC。对六个保护条件分别求可满足见证。中断要求已授权、无并发同步异常、SEIP 不发生外部覆盖、PC 偶对齐、向量模式可用且满足优先级条件。ECALL 和返回使用无中断且取指无需翻译的状态，另有下述差异条件。
3. `--addr` 使用指定 CSR 地址、任意缓冲写操作数、寄存器形式 x1 或立即数形式的五位 uimm、rd=x2，支持三种非零命令。检查全部参考 CSR 后态、特权、无异常、顺序 PC 和参考 x2 与 DUT `pending_old` 的一致性。后两项仍需和真实 NPC 及执行期 GPR 写回连接。条件含 M 模式或允许 S 访问的 Bare 模式、有效写缓冲、无中断和其他事件、复位 MISA 值及受影响寄存器的 WARL 限制。见证覆盖每个地址，未逐一证明各种命令从 ROB 可达。

## 已知差异与排除条件

| 路径 | 可观测差异 |
| --- | --- |
| `csr_irq.sv`、`csr_trap_class.sv` | 旧核 M 优先序 MSI、MTI、MEI，S 优先序 SEI、STI、SSI，S 类中断不按委托位转入 M。参考先选 M 级候选，再按 MEI、MSI、MTI、SEI、SSI、STI 选择。仿真复现同时 MTI、MEI 得到 cause=7，参考为 11。见 `irq_domain`，仅比较中断有无时使用较宽的 `irq_presence`。 |
| `csr_regfile.sv` | SEIP 只有一个存储位，外设有效时覆盖软件写。SAT 发现 CSRRC mip、源值 0x220、SEIP 注入为 1 会使软件清位丢失。比较时要求注入不改变本次合并后的 SEIP。机器中断挂起位还可被软件写，投影将实际机器位作为下一步的中断线，不保证外设来源正确。 |
| `csr_trap.sv`、`csr_trap_target.sv` | 旧核 xRET 不清 MPRV，返回使用原 EPC，非向量跳转直接送出原 tvec。要求 SRET 时 MPRV 为零，MRET 返回低权限时同样要求，返回 EPC 四字节对齐，ECALL 目标 tvec 低两位为零。 |
| `csr_trap_class.sv` | M 态 ECALL cause=11 依赖 medeleg[8]=0。M 态的部分异常仍会按委托位下放到 S。非法指令和 breakpoint 的 tval 策略也与参考不同。后两类尚未纳入 ECALL 证明。 |
| `csr_pkg.sv` | MSTATUS/SSTATUS、MEDELEG、MTVEC、MEPC/SEPC 的可见掩码、写掩码或保留位处理不同。MISA 在旧核可写，参考保持。SAT 对这些位施加局部限制，见 `warl`。MHARTID 在旧核有全写掩码，参考视为只读，未纳入写比较。 |
| CSR 实现范围 | 旧核没有 PMP、counteren 等寄存器，适配器相应端口填零。任何参考侧非零更新都必须另行处理。 |

以上差异条件用于局部定理和 SAT 查询，没有强制关闭原检查器断言。

## ROB 与 CSR 陷阱一致性

整机诊断 113 比较 CSR 节点 57100 与 ROB 节点 89897，由当前拍的 reset_n 使能。[TrapAgreement.on_trace](HumaDutTrapAgreement.v) 给出了该诊断通过的充要条件。[TrapPriority.encoded](HumaDutTrapPriority.v) 从首槽 147 位 ROB 行重建 12 个候选原因，经冲刷掩码、取反加一、按位与得到 89888。[TrapRoute.routed](HumaDutTrapRoute.v) 合并 M 和 S 两侧的陷阱路径，证明委托选择不改变是否接受相应原因。[TrapCases.exact_cases](HumaDutTrapCases.v) 在五位指令类型、三个页故障位、非法指令位、中断、冲刷及特权编码是否为 2 的有限域上检查分类。

复位解除且发生冲刷、未接受中断时，以下任一情形恰好导致两者不一致。

- 首槽是 ECALL，当前特权编码为 2。ROB 广播 ECALL，CSR 只为 U、S、M 三种编码选择 ECALL 陷阱。
- 首槽为 MRET 或 SRET，同时带指令、加载、存储页故障或非法指令标志。ROB 的异常信号包含这些标志，但优先编码先选择返回，CSR 没有收到相应的异常请求。

运行 `scripts/huma_trap_test.sh` 可复现 [HumaTrapTest.sv](../verification/tests/HumaTrapTest.sv)。它连接 RV32 的 rob_trap_ctrl 和 csr，开启 TTG_EBREAK_TRAP。每次复位后通过写缓冲提交 MSTATUS，再执行 MRET 进入四种编码之一。写入 0x1000 可使 MPP 为 2，返回后 privilege_q 确为 2。在单槽提交且无中断时枚举 4 × 32 × 16 组输入，观察到 16 组 ECALL 差异与 120 组 xRET 差异，共 136 组，符合上述判据。该测试直接提供 ROB 载荷，尚未证明从整核复位执行软件可达这些载荷。

[Grant.grant](HumaDutGrant.v) 证明 89888 的位 8 等价于首槽为 CSR、正在冲刷且没有 ROB 陷阱。它连接到实际写缓冲 valid，经过 [Transactions.bank_step](HumaDutTransactions.v) 用于 37 项 CSR 相关断言。对于 MSCRATCH、MTVEC、MEDELEG、MIDELEG、STVEC、SSCRATCH 和 SATP，双方均未写入时可直接证明保持。写入时仍需联系 DUT 写数据与参考候选值。在 [Refinement.bank](HumaDutRefinement.v) 中，另十个动态字段中的第 27 项已化为路由条件，其余九个仍需证明更新。

### 第 27 项特权级后态

[ModeDut.path](HumaDutModeDut.v) 和 [ModeTrace.captured](HumaDutModeTrace.v) 还原真实选择器与跨拍采样，包括进入 M/S、MRET 取 MPP、SRET 取 SPP 和保持旧值。所选路径不依赖六个未定义输入 379676–379681。[ModeEvent.normal](HumaDutModeEvent.v) 在无陷阱时追溯到 ROB 类型 14、15 和冲刷条件。[ModeRef.decode](HumaDutModeRef.v) 还原参考侧的委托及返回选择。

[ModeStep.transition27](HumaDutModeStep.v) 使用前拍诊断 113 的条件。整段轨迹中它已由 [Refinement.prefix](HumaDutRefinement.v) 的诊断义务提供。仲裁一致时，[ModePolicy.route](HumaDutModePolicy.v) 仍需在陷阱时核对 57020 与参考委托方向，在无陷阱时核对返回分类与 FTQ 指令及权限。MRET 需要 M 模式，SRET 检查当前特权和 MSTATUS.TSR。这里没有假设双方特权级后态相等。

### 第 24 项陷阱重定向

[Redirect.on_trace](HumaDutRedirect.v) 从实际节点 331438 追踪到 57113 的 M/S 陷阱向量、MRET 的 MEPC、SRET 的 SEPC 和普通重定向 158385。内外两级选择器都读 158383，故 382094 的任意值不影响结果。诊断 113 的条件排除了陷阱与返回同时选中的冲突。[Vector.shared](HumaDutVector.v) 把参考的同步、异步向量选择器接到前拍 MTVEC 和 STVEC，复用第 27 项的路由条件。

- 直接模式下，所选 tvec 低两位是 00。[RedirectStep.refine](HumaDutRedirectStep.v) 从实际信号证明同步异常和中断的目标相等。
- 向量中断下，低两位是 01。[IrqTarget.machine](HumaDutIrqTarget.v) 在 DUT 接受中断时将 57020 化为 56995，`pending` 证明所选路径的中断输入有效。[IrqVector.target](HumaDutIrqVector.v) 和 [Tvec.reference](HumaDutTvec.v) 分别证明 DUT 与参考目标等于四字节对齐的基址加四倍原因码，按 32 位截断。DUT 原因码取 57075 或 57096，参考优先链由 [CsrIrq.code](HumaDutCsrIrq.v) 还原。双方原因码相等仍是充分条件，上述 MTI 与 MEI 并发例子说明它不能无条件成立。
- [DirectTrap.paths](HumaDutDirectTrap.v) 也允许直接证明其他情况下的向量目标等式。对于低位为 01 的同步异常，旧核可能直接使用原 tvec，参考会对齐。尚未证明所有此类提交都能匹配。

### 中断仲裁与可达状态

[IrqDeleg.reachable](HumaDutIrqDeleg.v) 从首拍复位和实际写掩码归纳证明，任意后续拍均满足 `MIDELEG & 0x222 = MIDELEG`。初始寄存器可以任意取值。[IrqWindow.event](HumaDutIrqWindow.v) 证明关闭 58457 会同时阻断单提交和多提交，58583 必为零。因此只要是报告对应的 ROB 事件，采样窗口就已开启，且前拍已经经过复位。

- [IrqSample.captured](HumaDutIrqCapture.v) 追踪 MIP 的软件位、机器线以及 MIE、MIDELEG。两侧的全局使能源于同一个 [MSTATUS 和特权级](HumaDutIrqAllow.v)。[IrqCandidates.on_trace](HumaDutIrqCandidates.v) 计算参考侧先选 M 后选 S 的真实掩码。[IrqRoute.delegate](HumaDutIrqRoute.v) 证明 224307 位 0 对应实际选中的中断类别。
- [IrqSources.sources_match](HumaDutIrqSources.v) 核对 DUT 六路请求的实际门控。[CauseRequest](HumaDutCauseRequest.v) 使用 89888 的优先级性质，在已接受中断时排除同步异常输入。[CauseCode.result](HumaDutCauseCode.v) 逐项核对 10 路和 9 路请求、取反加一、与掩码、四位原因码合并。M 侧优先级为 3、7、11，S 侧为 9、5、1。
- [IrqExact](HumaDutIrqExact.v) 在实际提交事件上给出三个充要条件。`presence_iff` 表明中断有无一致，等价于存在 M 级可接收的未委托 S 类请求时，DUT 也有有效请求。只要 DUT 已接受中断，参考必接受。`route` 表明此时委托方向一致，等价于 M 类请求有效或不存在前述未委托请求。`exact_domain` 表明方向与原因码同时一致，等价于 [irq_domain](HumaCsr.v) 成立。直接模式只需要方向条件。

运行 `scripts/huma_irq_test.sh` 可复检 [组合电路测试](../verification/tests/HumaIrqTest.sv)。它连接 DUT 的 csr_irq、csr_trap_class、csr_trap_target、csr_trap 与生成的 RiscvTrans，固定 MIE 为 0xaaa，遍历四种模式编码（含保留值）、两位全局使能、六路挂起位、三位委托和两种向量模式。16,384 组输入中 DUT 接受 13,216 组，参考单独接受 592 组。DUT 接受的组中，444 组目标模式不同，5,400 组模式相同但原因码不同。所有输入都符合上述条件和对应的 PC 判断。每组通过 MRET 时钟沿装载测试模式，并变化 MSTATUS 的其他位。模式一致时还比较 MSTATUS、两级 EPC 和 TVAL，模式和原因码均一致时比较两级 CAUSE。比较取 csr_trap 的写使能与写值，未写入时使用该寄存器的旧值。这些数量描述测试向量，不能用于推断可达状态比例。

### 中断时保存原因与陷阱值

[CsrCause.controls](HumaDutCsrCause.v) 从 89888 的位 8 推出普通 CSR 写口 57254 关闭。M 级写使能为 57020，S 级实际写使能 57099 等于其取反。以下采样均由前一拍的实际寄存器更新方程和报告拍的参考组合方程推出。编号从零开始。

| 端口 | CSR | DUT 前态源 | 采样前态、后态 | 参考后态 |
| --- | --- | --- | --- | --- |
| 40 | MCAUSE | 235485 | 232768、232781 | 100543 |
| 45 | SCAUSE | 235478 | 232801、232795 | 100656 |
| 41 | MTVAL | 235488 | 232779、232792 | 100551 |
| 48 | STVAL | 235480 | 232804、232798 | 100661 |

- [CauseStep.transitions](HumaDutCauseStep.v) 在 DUT 接受中断且满足 IrqSources.domain 时，证明目标级的原因寄存器写入最高位为 1、低四位为选中原因码的值，另一级保持。参考值使用 [CauseRef](HumaDutCauseRef.v) 的节点 208710 和 224307 位 0。
- [IrqTval.zero](HumaDutIrqTval.v) 排除 89888 的位 6、5、4、7、11，证明节点 57119 为零。[TvalStep.transitions](HumaDutTvalStep.v) 仅要求中断目标级一致，证明目标级陷阱值清零且另一级保持。
- [Refinement.bank](HumaDutRefinement.v) 在这些路径移除了对应的后态前提。原因码不一致时仍保留原因寄存器的原有证明义务。同步异常和普通 CSR 指令也仍需单独处理。

### 陷阱 PC 与中断使能、挂起位

[FTQ 存储证明](HumaDutFtqPcBank.v) 使用八组 Rows 证书检查 64 行、每行八个 32 位 PC 的拼接顺序。[FtqPcIndex](HumaDutFtqPcIndex.v) 核对两级反码索引及有符号比较，两个保护选择器均走有效分支，填充值只需有定义。[FtqPcRead.read](HumaDutFtqPcRead.v) 证明节点 130106 和 130260 都等于用 ROB 首槽 57950 的 84–79 位和 78–76 位索引的同一 PC。[EpcTrace.report](HumaDutEpcTrace.v) 对同步陷阱和中断均证明，报告槽必为第 0 槽，参考输入 104617 等于前拍 130106。

[IrqEpc](HumaDutIrqEpc.v) 证明 DUT 向目标级的 MEPC 或 SEPC 写入原 PC，另一级保持。[EpcRef](HumaDutEpcRef.v) 证明参考保存值为 PC 除以 2 向下取整再乘 2。[EpcStep](HumaDutEpcStep.v) 在中断方向一致时，仅对目标级要求所选 PC 最低位为零。FTQ 的 slot_pc_q 没有整体复位，尚未从分配、有效性与退休次序证明所选 PC 始终满足此条件。

[IrqHold](HumaDutIrqHold.v) 从普通 CSR 写使能为零推导 MIE 读写采样值相等，并核对 MIP 在外部注入前的值。[Seip](HumaDutSeip.v) 将节点 323661 追到前拍输入 6 和 5。输入 6 为 1 时要求输入 5 与原 MIP 位 9 一致，其余情况不约束输入 5。[IrqMasks](HumaDutIrqMasks.v) 使用参考中断选择器及共享的比较器，验证 MIE 和 MIP 及别名。相应后态前提已从 [Refinement.bank](HumaDutRefinement.v) 的适用路径移除。

### 中断时 MSTATUS 和 SSTATUS

第 33、49 项共用比较器。[StatusDut.captured](HumaDutStatusDut.v) 从 89888 事件向量排除 MRET、SRET，使用 57020、57099 的互斥性，从四个掩码和三次按位或还原 57131，追踪普通写口和陷阱选择后的 323633 到后态采样 232791。[StatusRef.result](HumaDutStatusRef.v) 从参考侧委托位 224307[0] 还原 100484 的 32 位拼接。

- M 级接收时，MPP 保存前态特权级，MPIE 保存原 MIE，MIE 清零。
- S 级接收时，SPP 保存原模式的最低位，SPIE 保存原 SIE，SIE 清零。DUT 使用原模式等于 1 的判定。[StatusStep.permitted](HumaDutStatusStep.v) 和 transition33 从实际 S 级中断使能推出原模式只能为 0 或 1，无须额外排除模式编码 2。
- [StatusBits](HumaDutStatusBits.v) 逐位证明两种不同的拼接方式结果相同，包含保留位。[StatusStep.ports](HumaDutStatusStep.v) 只需要中断方向一致，允许原因码不同。

[IrqCoverage.all_ports](HumaDutIrqCoverage.v) 合并 71 项断言。[Refinement.prefix](HumaDutRefinement.v) 允许每次提交分别使用该中断定理或逐项契约。没有证明所有中断都满足该定理的五个前提。尤其是仲裁差异可由上文组合测试复现，PC 偶对齐仍依赖 FTQ 历史。

## M 模式同步异常的委派差异

[ModeNextPort.machine_fault](HumaDutModeNextPort.v) 是整机轨迹上的条件性失败定理。前提包括合法轨迹、活动报告槽、双方仲裁一致、非中断同步异常、诊断 113 无差异和旧模式为 M。若节点 89888 编码为 16、32、64 或 128（store、load、取指页故障或非法指令），且 MEDELEG 对应原因位置位，则第 27 项不成立。事件分类与原因码见 [ModeNextTrap](HumaDutModeNextTrap.v)。

DUT 的上述路径直接检查委派位。参考端在 M 模式下禁止向 S 委派。ECALL、EBREAK 不走这条路径。整机契约把路由一致性列为条件。该定理本身未给出从复位到这些前提的可达性见证。

## 普通 CSR 写入的低位条件

[CsrNormalMasked.exact](HumaDutCsrNormalMasked.v) 在有效的写入与发射对应条件下，将写值一致性等价地改写为 [CsrNormalBitMatch.consistent](HumaDutCsrNormalBitMatch.v)。置位、清位只需核对操作仍读取的旧值位。MEPC 的实际写值低两位必须等于旧低两位，SEPC 的实际写值最低位必须为零。普通 CSR 写口没有执行相同的低位裁剪。例如 MEPC 的旧低两位为零时，若实际写入值为 1，则低位条件不成立。该条件性差异不构成从复位出发的整机反例。

[TrapNextEpc.all_ports_iff](HumaDutTrapNextEpc.v) 已将活动中断场景下的 71 项检查等价化为物理节点 104617 的最低位为零且 SEIP 输入稳定。前提包括 DUT 已接收中断、历史使能与委派满足路由和仲裁条件、所选向量寄存器最后有效写入的模式为 0 或 1。第 37 和 51 项各自的[精确条件](HumaDutTrapNextSeip.v) 只在注入有效时要求输入值与旧 MIP[9] 相同。

### 第 113 项的状态来源

[TrapOrigin.diagnostic](HumaDutTrapOrigin.v) 把冲突条件移到物理 ROB 头项。xRET 路径检查异常位，ECALL 路径只对影响当前特权级的写入检查保留编码。[provenance](HumaDutTrapOrigin.v) 给出写 mstatus 的拍和消费 MPP 的 MRET 拍，并证明写入早于返回，期间至当前观察前没有复位。写值由真实 CSR 操作数、控制和读数据重建。尚需排除相关写入产生保留编码及 xRET 与故障位共存的情况。

## CSR 指令的 GPR 写回

[CsrPathMarkReplay](HumaDutCsrPathMarkReplay.v) 使用共用的译码、重命名和 ROB 回放证明，跟踪目的字段与写许可。[CsrPathMarkAddress.needs](HumaDutCsrPathMarkAddress.v) 给出第 67、68 项所需的目的寄存器条件，覆盖 `rd=x0`。该定理使用合法轨迹、退休事件、中断仲裁、指令匹配、无陷阱和 ROB 类型 7。它不要求提前给出 CSR 读回值。

[CsrPathGpr.reduce](HumaDutCsrPathGpr.v) 把 CSR 指令接入 [Refinement.reduce](HumaDutRefinement.v) 的 GPR 分支。对非零目的寄存器，证明从 [FU 读口](HumaDutCsrPathReadPort.v)、[整数口 0 仲裁](HumaDutCsrPathResult.v) 和 [ROB 完成拍](HumaDutCsrPathGroupDone.v) 追到写回数据。可选用的读值证明覆盖六种 Zicsr 操作，包括不修改 CSR 的读操作。[读口分类](HumaDutCsrPathReadFamily.v) 已接入 21 个 CSR。

[CsrPathFreeRetire.nonzero](HumaDutCsrPathFreeRetire.v) 将非零物理目的寄存器条件追到重命名分配和空闲表的最近写入。[FreeZero](HumaDutCsrPathFreeZero.v) 给出仍需排除的两类来源，即复位后未覆盖的空槽，以及退休释放计数允许写入的零编号。

[WawInduct](HumaDutCsrPathWawInduct.v) 处理同一分派组多次写同一寄存器的优先选择和移动消除。[ExtraInvariant](HumaDutCsrPathExtraInvariant.v) 将架构 RAT 的非零性质扩展到内部额外编号 32。[SnapInvariant](HumaDutCsrPathSnapInvariant.v) 对 8 个检查点各 32 个映射，沿实际写使能、选择和恢复寄存器回溯。[SnapRepair.sufficient](HumaDutCsrPathSnapRepair.v) 在无原子请求及待处理分支条件下，从分派历史证明选定检查点已写入。此路径仍需满足首次绕回前发生冲刷时的空闲表分配预算 `balanced`。

[RefEdge.tick](HumaDutCsrPathRefEdge.v) 核对 128 个物理寄存器的架构引用计数与每拍 8 个退休槽的增减。[RefBudget.coverage](HumaDutCsrPathRefBudget.v) 给出自复位起的累计上界 `takes ≤ 83 + gives + fee`。其中 `fee` 累计分配时引用数未归零和引用计数绕回却未释放两类事件。在释放数至多 32 的冲刷拍，证明累计额外事件至多 12 次就足够。也可使用 [RefLocal.conditions](HumaDutCsrPathRefLocal.v) 给出的逐槽条件排除这两类事件。尚未证明所有执行都满足这些界。

[MarkerOrigin.assigned](HumaDutCsrPathMarkerOrigin.v) 对非移动消除的整数目的寄存器，从真实退休槽回溯至重命名选择和空闲表最近一次写入。此处的来源结论不保证该编号在被取出时架构引用计数已经归零。

[LimitArrival.retired](HumaDutCsrPathLimitArrival.v) 将移动消除的退休槽追溯到重命名拍，证明当时 RAT 别名数与同拍较老通道计数之和至多为 6。[RefReach.retiring](HumaDutCsrPathRefReach.v) 在非原子请求和 `pending` 条件下允许用以下两项替代累计预算。可直接提供两项，也可用下文的联合归纳只证明第一项。

- [分配来源](HumaDutCsrPathRefSeed.v) 从最近一次初始化或归还，到本次分配指令退休前，没有其他槽改变该编号的引用数。
- [移动消除](HumaDutCsrPathRefBound.v) 改变映射时，退休槽之前的引用数不超过重命名拍得到的上界。

[RefPositive](HumaDutCsrPathRefPositive.v) 和 [RefConserve](HumaDutCsrPathRefConserve.v) 跟踪引用数为正的编号数量，因而无需额外排除八个退休槽同时减少同一个零计数编号的情况。

[PendingFinal.cleared](HumaDutCsrPathPendingFinal.v) 对满足普通主操作条件且同一代次仍在 ROB 中的指令，证明清除后待完成掩码保持为零。[PendingHold.blocked](HumaDutCsrPathPendingHold.v) 进一步证明，若 CSR 指令在清除后还要等到更晚的退休拍，中间每一拍都必须有误预测恢复信号 236994。

[CsrPathGpr.grouped 和 CsrPathSnapAllow.clean](HumaDutCsrPathGpr.v) 用 [FrontRetired.pending](HumaDutFrontRetired.v) 从合法轨迹和非原子请求推出分支标签条件。前者仍要求清除操作的来源归属，后者可用非原子请求和历史分配隔离条件推出所需的引用计数预算。

[IqPairUnique.pair](HumaDutCsrPathIqPairUnique.v) 比较两拍的物理标签所有者。对同拍和相邻拍，[unique 和 next](HumaDutCsrPathIqPairUnique.v) 分别推出 ROB 项唯一和期间没有重分配。[IqPairControl.exclusive](HumaDutCsrPathIqPairControl.v) 把该结论接入 `CsrPathGpr.checked`。此路径从合法轨迹和非原子请求范围推导唯一性。[IqPairMemory.integer_only](HumaDutCsrPathIqPairMemory.v) 利用内存生产者的分派类型与 CSR 类型 7 互斥，排除清 pending 时的内存生产者。[IqLoadMatch.issue](HumaDutCsrPathIqLoadMatch.v) 从合法轨迹和非原子请求范围推出清除当拍及后续修复拍的 `issuer`。其中内存响应的物理号通过 LDQ 地址生成、保持和读出三段证明与 ROB 记录一致。

[PendingControl.exclusive](HumaDutCsrPathPendingControl.v) 允许从较短的检查区间推出跨拍写回排他性。清除当拍要确认发射来源、活跃物理标签没有重叠、没有对该行非零标签的 LSU 写回。此后到退休前只需在误预测恢复拍核对发射来源和标签隔离。这些局部条件尚未对所有轨迹证明。

| 寄存器 | 额外读值条件 |
| --- | --- |
| MSCRATCH、SSCRATCH、STVEC、SATP、MEDELEG、MIDELEG | 无额外位对齐要求 |
| MCAUSE、MTVAL、SCAUSE、STVAL | 无额外位对齐要求 |
| MEPC、SEPC | MEPC 低两位为零。SEPC 最低位为零，参考信号 72518 为真时低两位均为零 |

[机器态 CSR 的读值证明](HumaDutCsrPathMachineMask.v) 还覆盖下列四项。物理读口可见部分参考读口会屏蔽的位，读值相等需要逐项处理。

| 寄存器 | 额外读值条件 |
| --- | --- |
| MIE | 从复位和每次写入证明保留位恒为零 |
| MTVEC | 最近一次写入值的第 1 位为零 |
| MISA | 最近一次写入值的第 29 至 26 位为零 |
| MSTATUS | 最近一次 MSTATUS 或 SSTATUS 写入值与 `0x8001e011` 按位与为零 |

[StatusShadow.replay](HumaDutStatusShadow.v) 证明在复位后的任一拍，DUT 寄存器 235490 的 `0xff81e615` 屏蔽域恰好等于最近一次状态写入数据 323818 与 `0x8001e011` 的按位与。复位重新清零，陷阱保存、MRET、SRET 保持这些位。RV32 版 `csr_pkg.sv` 的 MSTATUS 和 SSTATUS 写掩码分别为 `0x807ff9bb`、`0x800de133`，两者均可写入第 0、4、13、14、15、16、31 位。若自最近复位后没有写入，读值对齐条件自动成立。

| 其余读地址 | 额外读值条件 |
| --- | --- |
| [SSTATUS](HumaDutCsrPathSStatus.v) | 同一最近写入数据的 `0x80000011` 部分为零 |
| [SIE](HumaDutCsrPathAliasRead.v)、[MHARTID](HumaDutCsrPathHart.v) | 无额外读值条件 |
| [MIP](HumaDutCsrPathAliasWindow.v) | 从执行到退休，若第 11、9、7 位有外部更新，各自最后一次更新恢复至执行时的位值 |
| SIP | 只在第 9 位已委派时需要该位恢复。其余外部中断位不影响 SIP |

非零目的寄存器路径仍需要排除伪造的恢复行，确认清除 pending 位的写回来自 CSR 执行口，并检查写回排他性和 MISA 宽度。[FreeBudget](HumaDutCsrPathFreeBudget.v) 从八路计数和检查点恢复推出分配标签非零，仍需排除真实释放零编号，并在首次绕尾前少量释放且发生冲刷时检查提交分配预算。[写回许可](HumaDutCsrPathAllow.v) 与[发射目的标签](HumaDutCsrPathDstIssue.v) 已从电路推出。对 rd=x0，除共同的事件、仲裁和指令匹配前提外，只需无陷阱、ROB 类型 7 和目的寄存器为零。读值一致性和 CSR 寄存器本身的后态更新分别证明。

## 第 33 项的非状态 CSR 路径

[StatusOther.outside](HumaDutStatusOther.v) 沿参考电路的六条 Zicsr 写路径证明，地址既非 0x300 也非 0x100 时，写入选择器保留原有的陷阱返回结果。[StatusRoute.on_trace](HumaDutStatusRoute.v) 在无陷阱的 ROB 类型 7 退休时，证明其占第 0 槽、不会选择 MRET 或 SRET，并从 ROB 指令还原参考地址。DUT 端从写缓冲追溯到发射和 ROB 归属。该路径也覆盖不写 CSR 的读操作，且不需要给出操作数或写回结果。

剩余条件只涉及仍有效的写缓冲。若其最后一条命令在更早的 CSR 冲刷中遇到中断或页错且此前未被冲刷，当该命令指向 MSTATUS 或 SSTATUS 时，要求其数据与旧值在相应 DUT 写掩码内相等，即允许没有状态变化的遗留写入。实际写入这两个寄存器时仍需证明写入值一致。

## 中断抢占待提交的 CSR 写入

[CsrPathProgress.stale](HumaDutCsrPathProgress.v) 证明，无陷阱退休的只读类型 7 指令若仍见有效写缓冲，则从上次写入至退休之间必有一次类型 7 的冲刷，且发生了中断或页故障。该结论给出残留写入的必要条件。[CsrPathBundle.progress](HumaDutCsrPathBundle.v) 在只读路径上排除这段危险历史，写操作可以用端口归属证明或实际发射记录建立进展。

`scripts/huma_trap_test.sh` 的定向用例连接了 RV32 的 `rob_trap_ctrl`、CSR 写缓冲、寄存器堆和中断逻辑。先开启 MIE 和 MEIE，再暂存对 `mscratch` 的写入 `0x13579bdf` 并注入外部中断。中断请求由 CSR 模块生成，抢占 CSR 提交时 `grant=0`、`illegal=0`，此时 `mscratch` 保持零。下一次只读 CSR 操作未发送执行写请求，但获得提交许可后，旧值写入了 `mscratch`。Verilator 复现了这一行为。测试由外部驱动执行和 ROB 退休输入，尚未证明完整处理器能产生这段时序。

同一测试还覆盖第 33 项的风险。先写 MIE.MEIE 和 MSTATUS.MIE，然后暂存 `MSTATUS=0x00080000`，同步注入外部中断。中断拍的 CSR 提交许可为零，MXR 仍为零。下一条 MCAUSE 只读操作没有执行写请求，提交时缓冲地址仍为 0x300，提交后 MXR 变成 1。该用例直接驱动 ROB 退休和执行输入，只复现局部电路行为，尚未证明整机指令流能到达该状态。

`scripts/huma_csr_test.sh` 另对 32 个比特逐一写 MSTATUS，再以反码写 SSTATUS，随后写 MSCRATCH，逐拍核对屏蔽域和复位清零。

`rv32-legacy` 的 `csr.sv` 将 `drop` 接到 `rob_bcast_illegal_inst`。`csr_wbuf.sv` 只在复位、`commit_fire` 或 `drop` 时清除写请求。工作树另一版本的 D09 使用 `rob_bcast_flush & ~rob2csr_commit` 丢弃请求。当前证明遵循生成电路对应的 RV32 版本。[CsrPathSerialLive.clean](HumaDutCsrPathSerialLive.v) 只在 CSR 类型和缓冲有效时约束最近一次写入的冲刷历史。普通软件写入走 [CsrPathProgress.replay](HumaDutCsrPathProgress.v) 的执行使能路径。

### 第 37、51 项的只读 CSR 冲突

运行 [scripts/huma_csr_residual.sh](../scripts/huma_csr_residual.sh) 可复现 [HumaCsrResidual.sv](../verification/tests/HumaCsrResidual.sv)。测试向 `rob_commit_ctrl` 提供队首有效位和完成位，向 `rob_trap_ctrl` 提供 CSR 类型的队首项，向 `exu_ctrl_csr_req` 提供执行输入。真实 CSR 模块从复位启动，产生中断请求、读数据和写缓冲状态。ROB 模块产生中断响应和提交许可。测试未接入前端、调度器或完整 ROB，故只验证这段接口上的行为。

1. 写入 `mie=0x800` 和 `mstatus=8` 后，先执行 `CSRRS x3,mip,x0` 作对照。读取值为零，退休时 `commit=1`、`commit_fire=0`，MIP 保持零。
2. 执行 `CSRRWI x3,mip,2` 的同拍注入机器外部中断。下一拍 `interrupt_fire=1`，`single_commit=1`，`rob2csr_commit=0`，`illegal_inst=0`。写缓冲仍有效。随后撤销中断输入，队首保持空闲 20 拍。
3. 再次执行相同的只读指令。实际读使能为 1、写使能为 0，读值为零。退休时 `commit_fire=1`，目标地址为 `0x344`，原来暂存的数据 2 进入 MIP。只读指令意外置位 SSIP。测试始终关闭主管级外部中断注入，排除了 SEIP 注入覆盖。

[PipelineSeipRegister.decoded](HumaDutPipelineSeipRegister.v) 在合法轨迹、实际退休、RV32IM 历史约束、无陷阱、有效 CSR 指令格式和 RTL 已实现的 21 个地址下，从八路译码证明 ROB 类型为 7。[PipelineSeipHandshake.observed_read](HumaDutPipelineSeipHandshake.v) 对只读指令给出早于退休的实际握手和执行拍，证明执行拍写使能为 0、读使能为 1、地址来自该指令、读数据进入写回选择器，并且对应的 ROB 等待位清除。

[PipelineSeipSurvivor.live](HumaDutPipelineSeipSurvivor.v) 将缓冲有效等价为末次写请求确实发生，且从请求到退休前没有复位、CSR 提交许可或非法指令丢弃。[PipelineSeipLeak.readonly](HumaDutPipelineSeipLeak.v) 证明第 37、51 项各自通过的充要条件是 SEIP 注入不改变旧值，且残留命令没有改变任何参与比较、未被注入覆盖的位。发生残留改写时，`victim` 将来源定位到更早的同地址 CSR 被中断或数据页故障抢占。上述定理没有把缓冲为空作为前提。

[PipelineSeipSignal.ssip](HumaDutPipelineSeipSignal.v) 进一步给出两项同时失败的充分条件。在上述只读退休之前的某拍 `h`，要求 CSR 执行使能、MSTATUS.MIE 与 MIE.MEIE 均为 1，且外部机器中断注入有效并置位。下一拍无分支恢复，队首派发指令为 `CSRRWI mip`，立即数第 1 位不同于执行拍原有的 SSIP。区间持续供电，从抢占后的下一拍到只读退休前无其他冲刷。[PipelineSeipFront.full](HumaDutPipelineSeipFront.v) 从发射历史证明抢占时 ROB 非空，[PipelineSeipMeip.interrupt](HumaDutPipelineSeipMeip.v) 由此推导中断响应。[PipelineSeipTrigger.fault](HumaDutPipelineSeipTrigger.v) 追到被抢占指令、残留命令与后继只读退休。证明无需额外指定缓冲有效、无其他写、读结果或退休前的 SSIP。结论是满足这些时序条件的全核轨迹会触发差异，仍需构造从复位开始的全核轨迹来验证可达性。

### CSR 发射时读取 x0

[CsrPathBundle.source](HumaDutCsrPathBundle.v) 在寄存器形式的 CSR 写操作中按 rs1 是否为零分类。对 x0，[CsrPathIqZeroRetire.coherent](HumaDutCsrPathIqZeroRetire.v) 沿重命名、发射和缓冲区保持路径证明读取结果，免除该操作数的生产者条件。仍需满足所覆盖 CSR 地址、分配路由、请求完成和对应指令的来源条件。非零 rs1 仍需证明交接或实际转发数据一致。

### CSR 发射时读取非零整数寄存器

[IqByRetire.read](HumaDutCsrPathIqByRetire.v) 在无陷阱的相关 CSR 事件中，从 ROB 分配反查发射包和源寄存器采样，证明输入第 125 位为 1，物理标签等于采样时经组内旁路选择的 rs1 标签。该结论保留分配来源和 CSR 请求条件。

[CsrPathIqVersion.sound](HumaDutCsrPathIqVersion.v) 沿重命名历史证明非零源的采样值对应退休版本。CSR 的 rs1 通过 [IqVersionCsr.account](HumaDutCsrPathIqVersionCsr.v) 接入，Store 的 rs2 通过 [FwdControl.reduce](HumaDutStqFastTypeQBFwdControl.v) 使用同一定理。[IqReserved.secure](HumaDutCsrPathIqReserved.v) 在存活且未冲刷的 CSR 窗口内检查分配保护与旁路条件，仍需窗口内的局部条件。这里没有假定所有拍的重命名表都与架构表相同。

[IqRatExact.exact_count](HumaDutCsrPathIqRatExact.v) 把非零物理标签的 3 位引用计数与架构映射表中对应条目的数量联系起来，计入 x1 至 x31 和内部的第 32 项。[IqRatAlign.history](HumaDutCsrPathIqRatAlign.v) 用退休前缀、同拍 WAW 选择与旧标签的采样版本推导所需历史。[IqReserved.counted](HumaDutCsrPathIqReserved.v) 允许用这组条件和防溢出证明替代当前计数非零。仍需保护在途分配与空闲列表之间的间隔，并保证发射与旁路优先级条件。

[IqDependency.resolve](HumaDutCsrPathIqDependency.v) 统一处理 CSR 源、Store 数据源和退休旧标签。给定重定向历史，[IqOrdered](HumaDutCsrPathIqOrdered.v) 与 [IqPredecessor](HumaDutCsrPathIqPredecessor.v) 将 ROB 年龄关系与分配顺序联系起来。对同组旁路或普通重命名授权，[IqPrepaid.earlier](HumaDutCsrPathIqPrepaid.v) 由分派、ROB 存活与退休掩码证明生产者先退休，调用方无需逐个提供 `paid`。若最后事件是分支恢复，原入口允许给出保存点和恢复版本的关联。原有 `linked` 证据也可直接使用。

[IqDependency.automatic](HumaDutCsrPathIqDependency.v) 在非原子请求范围和 pending 条件下，结合退休、分派和采样证据，统一推出 x1 到 x31 的源版本关系。[IqCheckpoint](HumaDutCsrPathIqCheckpoint.v) 核对保存行归属，[IqRecovery.restore](HumaDutCsrPathIqRecovery.v) 把恢复后的版本追溯到更早的重命名拍。归纳按时间严格递减，可处理嵌套恢复。[PipelineVersion.linked、read](HumaDutPipelineVersion.v) 从退休槽和采样时序把这项结论用于 Store 的 rs2 和 CSR 的 rs1。此结论只涉及映射版本，物理寄存器内容、旁路与释放保护另行证明。

[IqByAccount.resolve](HumaDutCsrPathIqByAccount.v) 把该结论接入 [Bundle.source](HumaDutCsrPathBundle.v)。仍需证明采样时版本与退休架构版本一致。快速转发时需核对写入者，普通读时需排除保持区间内对目标标签的干扰。


### 重命名表的内部编号 32

[IqAmoTrace.ordinary](HumaDutCsrPathIqAmoTrace.v) 从译码和分派电路证明，在非原子请求范围内，实际发射的目的编号不会取内部值 32。[IqRatAlign.automatic](HumaDutCsrPathIqRatAlign.v) 将此结论与 x1 到 x31 的版本证明合并。结合 pending 条件和 `CsrPathRefReach.guards`，[counted](HumaDutCsrPathIqRatAlign.v) 推出引用计数历史。保留了原有的逐次采样证明入口。

[IqLimitReach.guards 和 history](HumaDutCsrPathIqLimitReach.v) 对引用计数和第 32 项的独占性做联合归纳，结合八路退休的计数变化，推出移动消除所需的上界。非原子请求范围内，[SnapAllow](HumaDutCsrPathGpr.v) 和 [IqReserved](HumaDutCsrPathIqReserved.v) 都可由 `FrontRetired.pending` 提供分支条件。可提供 `IqLimitReach.separated`，即历史各拍非移动消除分配使用的物理号满足 [RefSeed.separated](HumaDutCsrPathRefSeed.v)。


### 普通分配和移动消除的隔离

[IqMoveReal.source](HumaDutCsrPathIqMoveReal.v) 根据同组退休槽之间的 28 个比较器和移动消除信号，确定 MOVE 的物理号来自已有架构映射。[IqMoveOnly.separated](HumaDutCsrPathIqMoveOnly.v) 和 [reserved](HumaDutCsrPathIqMoveOnly.v) 将分配隔离要求收窄到普通分配。[SnapAllow.allowed](HumaDutCsrPathGpr.v) 可直接使用非原子请求范围。[IqPtrFinish.aligned_writer](HumaDutCsrPathIqPtrFinish.v) 按拍和退休槽顺序证明写者的重命名起点等于退休游标，覆盖分支恢复和整机冲刷。[IqLiveFinish.live](HumaDutCsrPathIqLiveFinish.v) 进一步排除仍保留的 ROB 项与已退休写者重复消费同一空闲表项。

[IqAfterDisjoint.distinct](HumaDutCsrPathIqAfterDisjoint.v) 利用同拍八路分配之后的引用计数，证明保留项的物理标签不会出现在下一拍的架构映射中。[CSR 源版本](HumaDutCsrPathIqVersionCsr.v) 和 [移动消除](HumaDutMoveProtected.v) 共用这一结果。`discipline` 可直接由非原子请求范围提供。[IqReserved.serial](HumaDutCsrPathIqReserved.v) 在非原子请求范围内仍需采样时的旁路选择。

[IqOnceRank.retired_once](HumaDutCsrPathIqOnceRank.v) 可用空闲表 FIFO 的地址和写入代次证明上述隔离。对同一重命名拍，端口顺序和分配排名排除重复消费。对不同拍，`recycle` 要求同一地址再次被消费时原内容已失效。对尚在途的保留项，[IqOncePool.live](HumaDutCsrPathIqOncePool.v) 仍要求它与较早退休的分配没有消费同一代内容。
