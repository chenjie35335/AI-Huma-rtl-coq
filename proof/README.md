# Huma RV32 与 CheckerWithAction

## 验证对象与复检

当前检出分支的主线 RTL 为 RV64。这里用 `scripts/huma_rv32.sh` 从 `rv32-legacy` 的 `b5a3b5278a94698f34dfd29c178f47d0a988b870` 提取 RV32，接线仅应用于暂存目录。参考模型取自已核对的 `nut-proof` 提交 `387e40a7c04a5a82db299235b5102fbceba3831a`，在该版本上应用 [Sv32 补丁](../verification/reference/sv32.patch)。参考模型采用 32 位物理地址和 Svade。

- VerilRocq 固定到支持 Rocq 9 的 `809e8ed832e46dc6d1a67b164f1663c4aec5e5af`。用 [Rocq 9.0.1 构建说明](BUILD.md) 复检仓库中的生成电路及证明。主命令为 `JOBS=24 scripts/huma_prove.sh validate`。
- 若重生成，先按 [参考模型](../verification/reference/README.md) 生成 SV，再用 `scripts/huma_checker.sh` 生成模块化 checker，按 [整机转换](../verification/dut/README.md) 准备 Python 依赖、检查接线和生成整机。整机前端使用 Slang 和 Pyosys，电路表达式与求值使用 VerilRocq。前端改写和二态降级属于信任边界。
- 观察逻辑在 [verification/rtl](../verification/rtl/)。共享 checker 用每拍自由选择的三位 `huma_sel` 观察八个提交槽之一。源寄存器取本槽前的架构状态，同拍更早槽的写回按程序序计入。CSR、访存、取指与翻译历史的采样时刻各异，应分别核对。[选择器依赖扫描](../scripts/huma_selector.py) 在生成电路上确认选择只影响 71 项 checker 断言的依赖锥，不影响任何时序更新。这是独立结构检查，Rocq 定理按每拍任意选择的轨迹量化。

[已知差异及局部排除条件](MISMATCHES.md) 按触发原因记录反例与待证边界。[SMT 和模型检测](INVARIANTS.md) 说明如何重跑候选筛选及回放反例。

## 顶层结论

[ProofScope.all_checks](HumaDutProofScope.v) 对任意前缀长度 `k` 证明每拍 `DutTrace.safe`，包括 71 项 CheckerWithAction 断言和 75 项适配器断言。该结论已接入 `ProofScope.execution`。它覆盖通用寄存器、Store 使能、掩码、位宽和数据、CSR 以及下一 PC。证明的对象是带观测逻辑的生成电路。结论有以下三个前提。

| 前提 | 含义 |
|---|---|
| [DutTrace.legal](HumaDutTrace.v) | 初始寄存器及各拍输入有定义，首拍复位有效，按生成电路的求值和时序规则执行。当前电路的 `assume_ports` 为空。 |
| [StqFastTypeQNoA.rv32im](HumaDutStqFastTypeQNoA.v) | 在规定的 ROB 入队和队列请求上排除 opcode 47。该限制保留非法编码、异常和中断的验证路径。 |
| `forall r <= k, ~ProofScope.mismatch env s r` | 精确谓词及证据分级见[差异登记](MISMATCHES.md#联合定理的精确排除)。该前提包含延迟写回期间特定的 PRF 异值读取，部分证据只到模块级。 |

`except_deferred_read` 只排除普通消费者的 `prf_mismatch`，此时所有断言通过**当且仅当**前缀内没有 `reproduced` 事件。它与 `all_checks` 都不要求调用方提供 `remaining_checks`、页故障权限或诊断地址不变式。若需要研究保留 PRF 冲突的轨迹，使用 `joint_remaining`，其剩余比较只涉及普通退休的 VPN 和消费者结果。下文的早期入口有各自的前提。

Sv32 验证按电路实际记录的翻译与访存事件进行，外部内存的全局一致性不在结论内。异常和中断路径受差异谓词限制。例如，在触发相应同步异常路由检查时，排除向量低两位非零、EBREAK 的 PC 非零以及 M 态 ECALL 且 MEDELEG[8] 置位的情况。中断路由另有仲裁、委派和 SEIP 变化等限制。

## 分层证明入口

[ProofScope.execution](HumaDutProofScope.v) 以同一条可容许执行为对象，保留初态、输入和前缀唯一性。原接口保存在 `ProofScope.legacy`。新接口直接使用退休拍的指令、翻译和操作数条件，调用方无需先构造 `CheckerOnly.requirements` 或 `Refinement.prepared`。旧的带回绕义务接口保存在 `ProofScope.previous_execution`。

[ProofScope.isa 与 verified](HumaDutProofScope.v) 使用 `instructions`、`~divergence` 和 `~collision`。在 RV32IM 范围内，任意长度前缀的 71 项 ISA 断言均由这些条件推出，146 项全部成立等价于前缀内没有适配器冲突。没有要求调用者再证明某些 checker 端口通过。若不排除同代次异值写回，可用下表中的 `safety`。

- `instructions` 仅检查实际选中的退休事件。DUT 接收中断时无需译码前提。普通 ALU、分支或访存拍仍需 89879 为零。FENCE 和 FENCE.I 可在冲刷拍退休。Sv32 路径仍需相应的 PTW 记录和访问许可。这两个早期定理未覆盖完整系统指令、同步异常与任意 Sv32 访问。
- `divergence` 包含 [IRQ-ROUTE 漏报](HumaDutPipelineIrqAdmits.v) 和原退休差异。[collision](MISMATCHES.md#ldq-wrap) 只作用于依赖寄存器的当前消费者，区分混合代次与回绕后的同代次异值。两者均以局部 RTL 复现为依据。
- [Load 入口](HumaDutPipelineLoadBoundary.v) 同时支持直通和翻译。对普通缓存路径，[matches](HumaDutPipelineLoadNormal.v) 已从 [实际采样和端口选择](HumaDutPipelineLoadNormalCache.v) 推出 LB、LBU、LH、LHU、LW 数据等式。该路径需要状态 9、上拍缓存命中、无设备或新翻译覆盖、所用通道无转发、本拍无重新采样且无异值冲突。另可使用 [single](HumaDutPipelineLoadNormalSingle.v)，在状态 9、本拍 taking 为假、上拍非设备且 PA 无新命中、无同槽转发和双返回时，自动推出缓存通路、端口选择和数据等式。对 MMIO，[Peripheral.exact](HumaDutPipelinePeripheral.v) 把数据等式化为对应宽度的符号或零扩展值域。LW 无额外值域要求，窄读仍需证明外设返回格式。其他来源仍须给出数据对应关系。出现异值时直接比较实际 PRF 写端口按位或与物理字抽取结果，不要求全局 `clean` 或局部 `boundary`。

[PipelineFenceRetire.checker](HumaDutPipelineFenceRetire.v) 在选中退休、RV32IM、DUT 无中断和同步异常、无 IRQ 漏报、opcode 15 且 funct3 为 0 或 1 时，接受直接取指或有遍历记录且许可的取指。此时 71 项通过等价于 Seip.stable。该路径已接入 `ProofScope.instructions`。证明覆盖退休可观察行为，尚未证明自修改代码的后续缓存一致性。

- [译码](HumaDutPipelineFenceDecode.v) 恢复 ROB 类型 8、13 和 barrier。[异常向量](HumaDutFenceFaultArithmetic.v) 排除参考端同步异常。
- [写回与访存](HumaDutPipelineFencePorts.v) 证明没有 GPR 写入或访存副作用。[下一 PC](HumaDutPipelineFenceNext.v) 覆盖顺序和冲刷重定向。[CSR](HumaDutPipelineFenceBank.v) 将 #37 和 #51 归约到同一个 SEIP 条件。

[ProofScope.joint](HumaDutProofScope.v) 在同一条轨迹上允许普通拍、CSR 读写、中断和同步异常交替。对任意合法 RV32IM 前缀，146 项全部通过当且仅当每拍满足 `agreement`。同步异常路径使用前一拍的 #113 和当前 71 项联合判定，前一拍 #113 从全前缀安全性取出。没有把异常字段正确性设为公理。

- 已从 `joint` 和 `execution` 移除 `domain`。选中退休、事件一致且 DUT 无陷阱时，[参考译码](HumaDutPipelineDomain.v) 由电路反推 60 个合法信号至少命中一个，并[排除 ECALL、EBREAK、DRET](HumaDutPipelineSystemExclude.v)。[CSR 地址](HumaDutPipelineIllegalTrace.v) 从无陷阱退休反推到 IDU，覆盖 [128 槽的非法位保持](HumaDutPipelineIllegalEdge.v)，无需假设地址范围。
- 普通指令的 `at_risk` 只在[实际异值双写与当前源相连](HumaDutPipelineConsumerTwin.v)时要求消费者判据。对整数、分支、STA、STD 和加载基址，分别从分配或发射历史推出唤醒时复位已释放，再从唤醒端口追回写回拍。[PipelineLoadTwin.both](HumaDutPipelineLoadTwin.v) 证明同一 LDQ 项的两个异值输入在这一拍都通过写回使能和屏蔽检查，目标为同一 ROB 和同一非零物理寄存器。没有这类双写时，`recover_consumers` 直接推出全部消费者判据。加载自身的返回值仍由 `aligned_delivery` 单独检查。
- [顶层判定](HumaDutProofScope.v) 的六项分别处理诊断、退休事件、普通指令输出、同步异常、xRET 和无陷阱退休的 CSR 效果。`bank_result` 对 CSR 指令检查写入与读回，其他指令统一在选中末槽时检查 SEIP。FENCE、FENCE.I、SFENCE.VMA 和 xRET 的末槽条件由 ROB 译码和退休掩码推出。普通指令输出与 xRET 的剩余条件不再重复检查 SEIP。
- [同步异常路由](HumaDutPipelineTrapRouting.v) 使用前一拍 #113 从网表恢复异常标签范围。通过 M 态委托和 ECALL 的精确判据后，按退休前模式、MEDELEG 和原因码选择 STVEC 或 MTVEC。断点的 TVAL 条件已推出 PC 为零，无需另查 EPC 对齐。
- [异常反向译码](HumaDutPipelineTrapBackReduced.v) 由 ROB 异常标签 2 和 2048 分别反推 ECALL 与 EBREAK 编码，并从 #113 恢复 ECALL 的特权限制。非法指令拒绝判据已排除 EBREAK。
- [同步异常翻译记录](HumaDutPipelineTrapStepPage.v) 已从电路及同步异常判据推出全部标签的取指故障位。数据页故障标签 16、32 对应的 Load 或 Store 与取指故障时注入的 NOP 互斥。翻译记录及地址条件仍需满足。
- [退休前的事件判定](HumaDutPipelineEventBefore.v) 根据机器级中断候选选择 MTVEC 或 STVEC。中断时检查向量低两位小于 2，同步异常时检查低两位为零。普通退休仅在选中末槽时检查 SEIP 稳定性。同步异常必定单槽退休，直接检查 SEIP。
- [普通退休的输出](HumaDutProofScope.v) 通过 `local_outputs` 消除了全局 `dependent` 门控。整数、分支、Store 地址、Store 数据和 Load 地址各自的冲突见证已足以推出关联事件。[Load 最后一次返回](HumaDutPipelineLoadFinalSample.v) 的存在性和唯一性已用于顶层及 `load_checks_verified`。写非零寄存器时只需核对实际返回的数据，仍需处理设备与同槽多路返回。
- [退休事件](HumaDutProofScope.v) 由 `retired_event` 按中断、同步异常、正常退休分类。正常退休已从顶层消除参考异常位 99521，改用[取指与访问许可](HumaDutPipelineAccess.v)。Load 和 Store 的对齐来自译码宽度和重建的有效地址。[分支与跳转](HumaDutPipelineBranchBefore.v) 仅在实际跳转时按退休前 MISA.C 检查目标地址的 2 或 4 字节对齐，JALR 先清除最低位。[正常退休的 Sv32 记录](HumaDutPipelineTranslation.v) 仅在取指翻译开启或实际 Load、Store 经数据翻译时要求提供。Bare 时记录条件已证明成立。M 态取指绕过翻译时，数据访问仍检查有效特权级。[同步异常的页表记录](HumaDutPipelineTrapRecords.v) 在取指页故障时检查失败记录，其他同步异常在开启取指翻译时检查成功记录。数据记录仅在 ROB 标签为 16 或 32 时检查。
- [普通指令的 #17–70](HumaDutPipelineRegularBank.v) 在选中、无陷阱且匹配普通指令译码时通过，当且仅当 19 项优先检查的条件及末槽 SEIP 条件成立。`ProofScope.bank_checks_verified` 单独证明仲裁一致时 #27–61 中除 #37、#51 外的 33 项。后两项共用末槽条件，外部引脚连续保持时也可直接推出。#0–1、#12–16 与 #2–11 的页表检查有独立结论。
- [普通退休的 19 项优先检查](HumaDutPipelineRegularBundle.v) 覆盖整数、分支跳转、Load 和 Store。选中无陷阱退休且属于上述编码时，`ProofScope.regular_checks_verified` 证明 #17–26、#62–70 全部通过等价于仲裁一致且满足 [outputs](HumaDutPipelineFiltered.v)。若无关联冲突或指令独立，且 Load 满足下面的数据来源条件，这 19 项只需仲裁一致。该结论已纳入 `ProofScope.execution`，无需假设其余 CSR、Sv32 检查通过。
- [Load 单项 #69](HumaDutPipelineLoadFinalSample.v) 在选中无陷阱 Load 且仲裁一致时，写非零 rd 只需核对最后一次返回。设备路径检查响应值和两个字节偏移。同槽异值返回使用[返回口位判据](HumaDutPipelineLoadBits.v)，其余路径检查实际端口值。单项证明不要求 #19 成立。联合判定可额外使用 #19 省去正常缓存路径的数据比较。
- [exact_ports](HumaDutPipelineLoadBits.v) 证明 WB3 对当前目标的 PRF 仲裁输入与该 LDQ 行参与返回的扩展值具有相同成员，无需假设端口唯一。冲突时只需检查异值返回口没有置目标之外的位，即可推出目标非零，联合判定已删除单独的非零要求。若没有单口返回目标值，还须每个目标置位都有来源。联合判定中的 [winner](HumaDutPipelineLoadFinalSample.v) 证明，选中的非转发缓存口参与返回时，后一个条件自动成立，只需排查其他返回口的额外置位。[Z3 检查](../scripts/huma_load_bits.py) 覆盖端口 14–17 的两到四路组合和各个选中口。
- [设备响应](HumaDutPipelineDeviceOffsets.v) 覆盖 LB、LBU、LH、LHU、LW 的全部 80 种偏移组合。`fits` 已从退休许可推出有效地址不会跨字。设备记录的偏移与有效地址偏移相等时，只检查响应是否按指令要求扩展，LW 自动满足。偏移不同时，零总是正确。唯一其他可通过的值是 LB 或 LH 的 0xffffffff，且设备记录的偏移小于有效地址偏移。可运行 `python3 scripts/huma_device_offsets.py` 用 Z3 复核位向量等价性。
- [同槽时序互斥](HumaDutPipelineLoadFinalSample.v) 消除了缓存选中口的偏移条件。PA 写入来自新地址生成或重放。新地址生成对应状态 1，重放对应状态 2 且该行没有已登记的 L2 请求。[quiet_or_vacant](HumaDutPipelineLoadNoTakeCache.v) 证明两种情况都无法接收缓存数据。结合 #19 和 [PA 保持](HumaDutPipelineLoadDeliveryExact.v)，五种 Load 均无需再检查旧 PA 或比较偏移片段。[Z3 回归](../scripts/huma_load_prior_offset.py) 区分无时序约束的候选差异与加入此互斥关系后的结果。
- [uncontested](HumaDutPipelineLoadFinalSample.v) 只要求写非零 rd 的最后一次返回中，缓存选中的非转发口实际参与 WB3 且同槽返回没有异值。旧的端口隔离条件可推出它，多路同值返回也在范围内。此时联合判定不再需要单独的 Load 数据条件。异值返回仍须排查额外置位，其他来源仍检查返回格式。
- [port_values 和 port_format](HumaDutPipelineLoadFinalSample.v) 在 #19 和仲裁成立时证明状态 9 的返回列表逐项等于上一拍数据经扩展后的列表。[exact_lanes](HumaDutPipelineLoadLaunchSet.v) 用状态 9 下已证明存在的返回口推出上电和同槽共享就绪位，参与端口列表完全由上一拍发射使能和槽号决定。[returned](HumaDutPipelineLoadLaunchSet.v) 从门级推出未被转发占用的缓存命中口必发射。无缓存响应时，发射列表必为单个转发口。单口和同值多口仅在单口转发或优先口被占用时比较数据。异值多口由 [trace](HumaDutPipelineLoadHazard.v) 推出混合代际或回绕，只有这些路径检查额外置位，优先口被占用且无目标值时才需检查缺位。uniform 证明非空同值列表的位判据等价于目标值在列表中。另可用 uncontested 直接完成无冲突缓存路径。Forward.same 和 [Z3](../scripts/huma_load_forward.py) 覆盖扩展方式无关的 0 至 127。
- [no_wbd 和 launched](HumaDutPipelineLoadFinalSample.v) 证明缓存优先口被占用时，转发必须指向另一槽，优先口编号大于 14，且所有本槽参与口均为编号更低的缓存返回口。即使实际只有一路发射，也能从两路响应推出 [代际条件](HumaDutPipelineLoadHazard.v)。[Z3 检查](../scripts/huma_load_preemption.py) 只检验四口仲裁组合。
- [cache_exact](HumaDutPipelineLoadFinalSample.v) 将缓存路径的目标值和参与端口值都还原为上一拍的缓存响应字。已证明所有参与口均非转发口。
- [单口转发](HumaDutPipelineLoadPortReport.v) 在状态 9、无缓存响应的联合路径中已自动闭合。[FwdFinal](HumaDutPipelineLoadFwdFinal.v) 从实际请求和 LDQ 保持关系推出 funct3，无需再核对转发原值或扩展方式。缓存分支仅在混合代际或回绕时要求数据检查。
- [缓存合并](HumaDutPipelineLoadMerge.v) 证明任意长度的按位或与 Load 抽取和扩展可交换。状态 9 仅在混合代际或回绕且较低编号参与口的有效片段不同于优先口时检查合并结果。比较范围为 LB/LBU 的 8 位、LH/LHU 的 16 位和 LW 的 32 位。[Z3 回归](../scripts/huma_load_merge.py) 覆盖 60 种组合。
- [逐口追溯](HumaDutPipelineLoadPair.v) 对每个异值低编号参与口分别证明混合代际或回绕。即使第三口过旧，同代次的两个口仍须满足请求顺序、不同银行和至少 40 拍的间隔。 优先口未被占用时，同代次比较仅在第 52 拍起保留，第 52 至 58 拍还必须有足够多的直接请求见证。
- [split_reply](HumaDutPipelineLoadPortReport.v) 证明优先口被占用、参与口均不等于目标片段时，合并正确要求优先口编号至少为 16，且至少两路低编号参与口的片段不同。[Z3 检查](../scripts/huma_load_split.py) 覆盖三种片段宽度，未引入时序假设。
- [保持路径](HumaDutPipelineLoadHeldExact.v) 将非状态 9、非设备返回追溯到连续状态 6 或 10 之前的采样拍。忙时已自动闭合，空闲时还需核对该拍数据。
- [整数写回](HumaDutPipelineIntegerDelta.v) 将 #69 的风险路径化为实际发射操作数差异对结果的影响，包括加减模差、移位窗口、乘积进位和除余特殊情况。
- [整数旁路](HumaDutPipelineIntegerCross.v) 将风险限定到同一 ROB、LDQ 和 PRF 的两次异值写回跨越发射的情形。
- [分支和 JALR](HumaDutPipelineBranchCross.v) 从发射端口的使能和源标签还原 PRF 实际读值，复用整数路径的双写追溯。联合判据和单项 #24 均只在跨越发射的两次写回改变源值时检查冲突影响。[Store](HumaDutPipelineStoreCross.v) 对地址和数据分别使用同一追溯，保留页内偏移和写入宽度判据。
- [共同写回条件](HumaDutProofScope.v) 的 linked_crossing 把实际源寄存器、采样拍、ROB 编号和 LDQ 槽绑定到同一冲突。第一笔写回处于状态 9，为多路返回按位或，第二笔处于状态 6，等于首笔的优先口值。[写回数据证明](HumaDutPipelineIntegerWbData.v) 表明首笔只能额外置位。源独立或没有该冲突时，普通指令端口通过等价于仲裁正确且 Load 满足 delivery。
- [保持路径](HumaDutPipelineLoadHeldAutomatic.v) 已消去非设备起点的数据检查。[状态 9](HumaDutPipelineLoadPortFree.v) 中缓存优先口必定参与返回，原缺位补偿分支不可达，仅检查较低优先级口引入的额外置位。
- [CSR 读回](HumaDutPipelineZicsrTiming.v) 从实际 CSR 写回时刻恢复 MIP 和 SIP 的采样拍，连续恢复时按 ROB pending 和恢复信号回溯，只核对相关中断位的变化。
- [CSR 写入](HumaDutPipelineZicsrWrites.v) 按地址覆盖 21 个写入目标。
- [CSR 掩码](HumaDutPipelineZicsrMasks.v) 统一不同 rd 的可见位和保留位检查。[整数源](HumaDutPipelineIntegerMonotone.v) 复用两个源的按位置位关系，比较操作仅核对是否跨越原比较边界。
- [RV32M](HumaDutPipelineIntegerMultiply.v) 按高半积、商和余数范围验证结果保持，含除零和有符号溢出。[CSR 纯读](HumaDutPipelineZicsrIdle.v) 仅在缓冲器有效时检查残留命令实际改变的可写位，另核对外部 SEIP。
- [跳转目标](HumaDutProofScope.v) 的 jump_failure 证明未对齐反例与 checker 通过矛盾。[SEIP 采样](HumaDutPipelineSeipSampleGap.v) 将读 MIP 或 SIP 时可见的第 9 位变化与退休沿的注入分开。[MIP 采样](HumaDutPipelineMipSampleGap.v) 分离了第 7 和 11 位变化。
- [普通指令的 SEIP](HumaDutPipelineSeipTerminal.v) 将最后提交槽的外部输入变化精确分离，命中时 #37 和 #51 同时失败。[Load 与 Store 页故障](HumaDutPipelineTrapDiagMemory.v) 的同代诊断地址必须来自写回。[MMIO](HumaDutPipelineLoadHeldMmGap.v) 分离环境直通窄读扩展错误。[AXI](HumaDutPipelineLoadHeldMmBusClosed.v) 已由 LLC 响应 ID 与总线采样时序证明消除。held 的零值结论只适用于定理指定的采样条件，不代表所有读取均为零。
- [joint_remaining](HumaDutProofScope.v) 将整条轨迹的安全性等价分为无[已登记差异](MISMATCHES.md#联合定理的精确排除)与 remaining_checks。普通指令的 CSR 寄存器比较已由 bank_gap_exact 双向分解，包含读回、写入和引脚差异。中断分支已无额外字段要求。[主操作码](HumaDutPipelineMajorRetired.v) 已从八路译码追溯至退休。[取指翻译](HumaDutPipelineFetchGap.v) 的根页号差异及 PTE 支持范围已分入 reproduced，[普通访存权限](HumaDutPipelinePermissionOrigin.v) 由四路 Load、三路 Store 的最后写入、八个退休槽的代际检查和权限状态保持推出。[普通退休](HumaDutPipelineTranslationTail.v) 仅在写回冲突可能改变 VPN 时还需证明页表索引一致。[旁路消费者](HumaDutPipelineMemoryRisk.v) 按物理标签最近两次非空写回和实际使用的位宽筛选，[立即数 ALU](HumaDutPipelineImmSaturated.v)、[寄存器 ALU](HumaDutPipelineRegSaturated.v)、[分支与 JALR](HumaDutPipelineBranchSaturated.v) 结果不受旁路碰撞影响的已证情形除外。[页故障权限](HumaDutPipelineFaultDenied.v) 由同代最后一次翻译端口与故障标志推出。[Load 与 Store 页故障的页表索引](HumaDutPipelineFaultIndices.v) 已由最后一次诊断写入、同代翻译记录及诊断地址一致性推出。
- [except_deferred_read](HumaDutProofScope.v) 在额外排除[延迟完成期间的实际 PRF 异值读取](MISMATCHES.md#ldq-延迟完成时的-prf-中间值)后，将全部安全断言归约为无已登记差异。该排除依据局部 RTL 复现，整核可达性尚未确定。
- [普通指令](HumaDutPipelineRegularReport.v) 复用 #25 的仲裁结果推出取指接受、分支对齐和访存许可，四类共享 SEIP 与翻译记录。系统指令在顶层也由仲裁推出取指和权限条件。空拍无需 LDQ 历史。[#25、#26](HumaDutPipelineTrapEvent.v) 推出中断无漏报，未接收中断时还要求同步异常标志一致。未接收中断时检查 `PipelineIrqAdmits.request=false`。接收中断时已从采样信号推出无漏报，直接判定 [irq_gap](HumaDutPipelineTrapTop.v) 中的中断源、向量模式、PC 对齐和 SEIP 条件，不要求排除 LDQ 碰撞。以上事件条件由 `agreement` 检查。[普通退休入口](HumaDutPipelineRegular.v) 只需退休指令属于整数、分支跳转、Store 或 Load 编码。已从 `joint` 的前提移除 89879、`route`、无退休差异、无碰撞、PTW 历史和数据供应。[非冲刷拍](HumaDutPipelineOrdinaryExact.v) 的取指、对齐和访问许可在顶层由事件一致性推出。
- [冲刷原因](HumaDutPipelineFlushCause.v) 与[普通指令译码](HumaDutPipelineFlushDecode.v) 排除系统类冲刷。[违规标记归属](HumaDutPipelineFlushOwner.v) 从 LDQ 实际写回、同拍分配及 ROB 保持区间，证明普通指令无陷阱冲刷只能来自 Load。此时比较[地址、位宽和非零 rd 写回值](HumaDutPipelineLoadFlushPorts.v)、页表记录及 [SEIP](HumaDutPipelineLoadFlushBank.v)，[恢复 PC](HumaDutPipelineLoadFlushNext.v) 为当前 PC 加 4。`store_outputs` 已从无陷阱 Store 推出 89879 为零。
- [branch_checks_verified](HumaDutProofScope.v) 覆盖选中无陷阱的六种条件分支、JAL 和 JALR。在仲裁一致时，[18 项优先检查](HumaDutPipelineBranchBundle.v) 直接通过，含链接寄存器写回。#24 仅在[关联冲突](HumaDutPipelineBranchConflict.v)改变了对应源的实际读值，且改变了条件分支的比较结果或 JALR 基址时，才需检查[发射端影响](HumaDutPipelineBranchBundle.v)。此时条件分支通过当且仅当 32 位分支偏移等于 4。JALR 令 a、b 分别为发射基址和参考基址，c 为共同立即数，通过当且仅当 `(a-b+(b+c) mod 2) mod 2^32 < 2`。证明复用了 FTQ 指针、指令长度、发射字段与退休记录的对应关系。[Z3 复核](../scripts/huma_branch_effect.py) 覆盖六种分支和 JALR 的奇偶及回绕边界。JAL、JALR 基址为 x0、两源的物理寄存器版本相同，以及 [BLTU/BGEU 的 rs2 为 x0](HumaDutPipelineBranchUnsigned.v) 均无需该核对。最后一项从实际发射端口和参考操作数分别推出无符号比较结果。
- [分支对齐](HumaDutPipelineBranchLow.v) 已接入取指与访问许可。JALR 在 MISA.C 开启时总是对齐，关闭时要求基址与立即数之和模 4 小于 2。直接跳转和已跳转的条件分支使用偶数偏移量，开启 MISA.C 时只需 PC 偶对齐。仲裁仍需检查取指接受和中断漏报。`python3.11 scripts/huma_pc_sat.py` 在 Bare M 态、无中断、关闭 C 的组合电路上检查八种指令。条件分支允许替换为保持比较结果的任意一对输入。除对齐与未对齐各八种情况外，六种条件分支均找到了两个输入同时改变的对齐见证。
- [integer_checks_verified](HumaDutProofScope.v) 单独覆盖 RV32IM 整数算术、立即数与 U 型整数操作。选中无陷阱退休且仲裁一致时，[#17–26 和 #62–68](HumaDutPipelineIntegerBundle.v) 直接通过，#69 等价于 [PipelineIntegerConstant.check](HumaDutPipelineIntegerConstant.v)。仅在实际完成该 ROB 项的发射拍上，所用源的[双发射冲突](HumaDutPipelineIntegerConflict.v)对应的旁路网络读值与该物理版本历史值不同、不满足直接写回判据且运算结果未被证明固定时，才需[比较实际发射结果](HumaDutPipelineIntegerGrant.v)。`exists_grant` 在有限历史上构造发射记录，`unique` 利用 ROB 唯一完成拍、六路发射唯一性与最后一次有效使能证明操作数对唯一。普通 ALU 和立即数使用短流水线，乘除法分别使用乘法定长和除法最后接收时序。`actual` 证明发射结果等于 PRF 历史读值。顶层只需该结果与参考源版本的运算结果相同。`narrow` 证明其他候选发射拍上的冲突无需比较。OP 检查两个源，OP-IMM 只检查第一个源。该定理不需要 CSR 或 Sv32 遍历记录通过。

[长流水线恒值证明](HumaDutPipelineIntegerGrant.v)通过 [PipelineOperands.issued](HumaDutPipelineOperands.v) 复用短流水线的物理源读取证明。即使发生上述冲突，以下情况也无需额外的结果比较。

- MUL、MULH、MULHSU、MULHU 任一物理源标签为零，结果为零。
- DIV、DIVU 除数标签为零，结果为全 1。
- REM、REMU 被除数标签为零，或者两个物理标签相同且参考版本读值相同，结果为零。

[SMT 边界测试](../scripts/huma_m_fixed.py)独立检查上述运算恒等式。余数指令的除数为零时返回被除数，除法两源同为零时返回全 1，因此不能把前者统一判为零或把后者统一判为一。
- #69 从[发射队列恢复物理标签和版本时刻](HumaDutPipelineOperands.v)，按[六路执行结果](HumaDutPipelineAluEffect.v)追到[最后一次写回](HumaDutPipelineAluReplay.v)。SUB、XOR、SLT、SLTU 的两个源物理标签相同且历史读值相等（版本时刻可不同），SLTU 的右源标签为零，SLL、SRL、SRA 的左源标签为零，AND 的任一源标签为零，或 ADD、OR 的两个源标签均为零时，结果均为零，即使有旁路冲突也无需逐个核对操作数。[组合 SAT 检查](../scripts/huma_alu_sat.py)另行验证了 SUB、XOR、AND、SLT、SLTU、SLL、SRL、SRA、ANDI、ORI、SLTIU 替换输入后结果保持不变的情形。[移位和比较的写回证明](HumaDutPipelineExtraReplay.v)通过[实际发射端口](HumaDutPipelineFlexible.v)逐路核对结果，再证明合并写回等于参考值。
- 对 ANDI 0、SLTIU 0 和 ORI -1，[constant_imm](HumaDutPipelineExtraReplay.v) 追踪派发包内的符号扩展立即数，允许六个执行端口各自读取任意 32 位左源。前两种写回零，后一种写回 0xffffffff。该判据已纳入 [PipelineIntegerConstant.fixed](HumaDutPipelineIntegerConstant.v)。
- [store_checks_verified](HumaDutProofScope.v) 在选中无陷阱 Store 的 RV32IM 前缀上直接证明 [103987 写使能、104019 位宽、掩码和按队列地址选通的数据](HumaDutPipelineStoreControl.v)。对齐时按写入宽度和字节偏移计算数据。与 ISA 比较的 [#17–26 和 #62–70](HumaDutPipelineStoreBundle.v) 通过当且仅当无中断漏报、取指和访问许可通过、地址对齐，且发生源冲突时地址和写宽内的数据一致。由这些局部条件推出完整 `lanes`，无需全局 `agreement`。
- [整数写回](HumaDutPipelineIntegerBefore.v) 的 `total` 证明合法 OP 和 OP-IMM 均有运算结果，`reference` 将九类运算与电路写回值关联，`exact` 在需要比较时将原写回条件双向化为退休前的寄存器版本和指令运算。LUI 和 AUIPC 已由直接路径覆盖。[分支和跳转](HumaDutPipelineBranchTarget.v) 检查目标对齐，源冲突时比较 ROB 目标与参考后继 PC。
- [独立 Store 判定](HumaDutPipelineStoreLocal.v) 已接入 `store_checks_verified`。在上述退休条件下，19 项联合通过等价于仲裁一致、`address_ok` 和 `data_ok`。仲裁一致时，其余 17 项无需地址或数据冲突前提，#21 和 #23 分别与两个条件等价。#21 通过即可按重建物理地址推出完整字节选通，无需 #23。队列地址自然对齐时，即使 #21 失败，#23 也等价于按该队列偏移选通的数据与退休版本 rs2 的有效字节相同。反向证明利用非负左移的单射性。
- [Store](HumaDutPipelineStoreExact.v) 的 #21、#23 在安全访存条件下等价于队列物理地址与参考地址相同、队列数据与 rs2 在实际写宽上相同。[分开处理两个源](HumaDutPipelineStoreSplit.v)，[地址判据](HumaDutPipelineStoreBase.v) 从最后一次 STA 的实际响应和[翻译记录](HumaDutPipelineStoreLeaf.v)推出，#21 失败当且仅当该次发射发生源冲突且旁路基址与参考版本在有效低位不同。最后一次 STD 源冲突时，直接比较发射拍的旁路网络读值与退休 rs2 版本的低 8、16 或 32 位。证明从物理标签、写回和旁路选择追到队列字段，无需额外假设队列数据正确。[退休前的 Store 比较](HumaDutPipelineStoreBefore.v) 用重建的有效地址和 Sv32 记录计算物理地址，从同槽 rs2 版本读取数据，按指令确定写宽。[store_outputs](HumaDutProofScope.v) 同时给出[退休前表达式](HumaDutPipelineStoreLocal.v)与电路信号的结论，由每拍 `agreement` 推出 103987 写使能、宽度和掩码、按地址偏移的字节选通及对齐数据，对发生冲突后仍满足比较的写入同样成立。
- [Load](HumaDutPipelineLoadLocal.v) 在选中无陷阱退休、RV32IM 前缀和中断仲裁一致时，直接证明 #17、#18、#20、#67、#68。正常和冲刷路径共用 [地址证明](HumaDutPipelineLoadFieldMapped.v)，#19 失败当且仅当最终选中的基址发生[影响有效低位的冲突](HumaDutPipelineLoadBase.v)。#19 和 #21 共用立即数消去证明，直通比较 32 位，Sv32 的 4 KiB 页比较低 12 位，4 MiB 页比较低 22 位。[SMT 检查](../scripts/huma_load_base.py) 覆盖三种宽度下的消去、偏移、别名和回绕。[联合判据](HumaDutPipelineLoadDeliveryExact.v) 在 #19 地址相符时，将非零 rd 的 #69 归约为最后一次实际返回。普通缓存路径由保持的 PA 低位和译码宽度直接推出结果，即使之前发生地址源冲突也适用。同槽异值返回比较实际合并值，设备返回的[地址偏移一致性](HumaDutPipelineLoadPaActual.v)由 #19 推出，联合证明只需检查设备返回值的扩展。其他路径仍需检查返回格式。`ProofScope.load_checks_verified` 给出这组 19 项断言的双向判据。单独验证 #69 时没有 #19 前提，因此无地址源冲突时检查[返回数据](HumaDutPipelineLoadFlushValue.v)，有冲突时按退休前 LDQ 数据与写回历史比较。
- [FENCE 和 FENCE.I](HumaDutPipelineFenceExact.v) 在 `joint` 中复用统一的 CSR 判定，仅需选中退休、DUT 无陷阱、opcode 15 且 funct3 为 0 或 1。71 项通过等价于无 IRQ 漏报、取指被接受、启用翻译时 Sv32 取指记录一致以及 SEIP 稳定。该入口无需取指历史或无碰撞前提。
- [SFENCE.VMA](HumaDutPipelineSfence.v)、[WFI](HumaDutPipelineWait.v) 和 [MRET/SRET](HumaDutPipelineReturn.v) 复用[系统指令证明](HumaDutPipelineSystem.v)。从指令和退休事件推出 ROB 类型及无寄存器写回。无陷阱退休时，检查中断漏报、取指接受、权限、Sv32 记录和 SEIP。WFI 仅在末槽要求 SEIP 稳定，并已证明不冲刷且 PC 加 4。SFENCE.VMA 检查 TVM，WFI 检查 TW 和特权级，MRET 要求 M 态，SRET 检查特权级和 TSR。
- xRET 的 [#24](HumaDutPipelineReturnNext.v) 要求所选 EPC 按 misa.C 对齐。[#26–61](HumaDutPipelineReturnBank.v) 要求 SEIP 稳定，且 MPRV 为零或本次 MRET 返回 M 态。两个判据均保留在结论中，未假设差异状态不可达。
- [joint_split](HumaDutProofScope.v) 将正常退休 xRET 的 EPC 和 MPRV 差异单独列为 return_gap。return_failure 证明该事件必导致当拍检查失败。排除该事件后，仍需证明 other_checks 中的诊断、退休事件、普通指令、同步异常和 CSR 条件。[完整 SoC 复现](MISMATCHES.md#ret-从复位到-xret-的-soc-复现) 含十组测试。
- [JALR](HumaDutPipelineBranchDelta.v) 的两个异值源仅在差 1 且参考和为偶数，或首次写回为 0xffffffff、参考为零且立即数为奇数时保持相同目标。[Z3](../scripts/huma_jalr_delta.py) 核对两种情形和取消单向置位约束的对照组。
- [Load 地址](HumaDutPipelineLoadExtra.v) 和 [Store 地址及数据](HumaDutPipelineStoreExtra.v) 只检查有效宽度内首次写回额外置位的比特。
- [同步异常](HumaDutPipelineTrapDecision.v) 的 `sync` 入口只需选中退休、无中断且同步异常置位。已消除 `passive` 和 `inspect`。参考端若真正发起 [CSR 写](HumaDutPipelineTrapPassive.v)，或接受 [FENCE、FENCE.I、获准的 SFENCE.VMA](HumaDutPipelineTrapFence.v)，则同步异常为零，与仲裁一致且同步异常置位矛盾。[取指和数据翻译记录](HumaDutPipelineTrapWalk.v)已从入口前提移到结论，按实际请求比较。[#2–11 反向证明](HumaDutPipelineWalkContract.v)从端口通过恢复完整遍历条件。[断点译码](HumaDutPipelineTrapDecoder.v) 已由八槽 ROB 证明，调用方无需提供 decoder。
- [异常判据](HumaDutPipelineTrapDetail.v) 检查中断漏报、M 态委托差异、异常存在、向量低位、PC 奇偶性、原因、TVAL 和 SEIP。原因一致后，低特权级的委托一致性由两端使用相同原因位推出。取指页错的 TVAL 无额外条件。数据页错仍需 [ROB 载荷等于 VA](HumaDutPipelineTrapAddress.v)。断点需要 FTQ PC 为零。#113 已从前拍适配器诊断推出。
- [同步异常](HumaDutPipelineTrapBefore.v) 从退休前状态、指令译码和权限恢复取指页故障、ECALL、访存页故障、非法指令和断点的原因判据，数据页故障的 TVAL 只需比较 ROB 载荷和退休版本的有效地址。M 态 ECALL 且 MEDELEG[8] 置位时，[原因不一致](HumaDutPipelineEcallExclude.v) 排除全通过。这个条件在结论中检查。
- [Sv32](HumaDutPipelineWalkReport.v) 在选中且未接收中断时统一检查一次。[取指旁路](HumaDutPipelineFetchBypass.v) 直接证明记录成立。翻译开启时检查根地址与必要的下级地址，[页错误](HumaDutPipelineFetchFault.v) 路径核对故障标志，接受取指时还核对 PA。[数据请求](HumaDutPipelineWalkRequest.v) 当且仅当取指接受、编码是 Load/Store、数据翻译开启且地址对齐。查询地址由 [satp、根 PTE](HumaDutPipelineDataExact.v) 和 [退休版本 rs1 加 I/S 立即数](HumaDutPipelineDataEffective.v) 推出。
- [Zicsr 的 #17–70](HumaDutPipelineZicsrBefore.v) 已接入 `ProofScope.csr_checks_verified`。仲裁一致时 #17–26、#62–68 直接成立。#26–61 的 CSR 写入及 [#67–70 的读回](HumaDutPipelineZicsrReadState.v) 从退休前状态、外部输入与实际写回历史判定。只读退休遇到遗留写入时，[缓冲地址判据](HumaDutPipelineZicsrBuffered.v) 在 15 个独立寄存器中只比较实际命中的一项。状态和中断别名按各自掩码检查，未命中 MIP 或 SIP 时只需 SEIP 引脚条件。
- [简化路径](HumaDutPipelineZicsrPlain.v) 在 MXL≠2 时直接证明 MCAUSE、MIE、MTVAL、MSCRATCH、MIDELEG、STVEC、SCAUSE、SSCRATCH、STVAL、SIE、SATP、MHARTID、MEDELEG 的读回。前 12 个地址实际写入时，或 13 个地址只读且旧写口关闭时，#17–70 只需取指、权限、无漏报和 SEIP 条件。MHARTID 写入依然被权限条件拒绝。读回和写入可独立简化。rd=x0 且只读时，只要旧写口关闭就无需位宽或读值条件。rd=x0 且 CSRRW/CSRRWI 写前 12 个地址时，MXL=2 也可使用该简化路径。除 MXL=2 的置位、清位写入外，SIP 写入只需检查 SEIP 稳定。MIP 写入在未注入 SEIP 或写结果第 9 位不变时也满足这一归约。非零 rd 的返回值另行判定。
- [Zicsr 退休](HumaDutPipelineZicsrRetire.v) 接入 joint 和 execution。六种编码共用[访问权限判据](HumaDutPipelineZicsrPermit.v)。在 DUT 无陷阱且满足 operation 时，71 项通过等价于无中断漏报、取指接受、访问许可、中断注入、寄存器写回和下列写入差异位均一致。寄存器源来自[发射和写回历史](HumaDutPipelineZicsrGrant.v)。
- [权限与执行范围](HumaDutPipelineZicsrPrivilege.v) 直接覆盖[地址表](HumaDutPipelineSeipKnownBus.v)中的 21 项。合法 RV32IM 前缀上选中无陷阱的 Zicsr 候选时，M 态可读取全部地址并写入除 MHARTID 外的 20 项。S 态只允许表中低于 0x200 的地址，且访问 SATP 要求 TVM 为零。若 U 态对这张表的访问无陷阱退休，则 71 项不可能全部通过。此结论未断言该事件从复位可达。
- [M 态 direct](HumaDutPipelineZicsrMachine.v) 和 [M/S/U selected](HumaDutPipelineZicsrPrivilege.v) 均无需位宽、旁路、读值、缓冲清空或取指历史前提。MXL=2 且读改写时，[写口](HumaDutPipelineZicsrWideBank.v) 使用零作为参考旧值，分别比较[异常寄存器](HumaDutPipelineZicsrWideTrap.v)与[状态及中断位](HumaDutPipelineWideMasks.v)的有效结果。
- [Sv32 取指](HumaDutPipelineZicsrFetch.v) 在启用翻译且参考接受时，由 [#6–11](HumaDutPipelineWalkReverse.v) 反推并正向验证[退休记录](HumaDutPipelineFetchExact.v)。检查根查询有效位和地址，若根指向下级页表则检查下级查询，再比较故障位和按页大小拼接的物理地址。M 态自动满足此项。
- [#67–70](HumaDutPipelineZicsrReturn.v) 通过 [#69 反向定理](HumaDutPipelineGprReverse.v) 和 [DUT 实际采样拍](HumaDutPipelineZicsrSample.v) 判定。rd=x0 无需检查读值。非零 rd 时，[端点判据](HumaDutPipelineZicsrEndpoints.v) 已证明只需比较实际采样拍与退休前的挂起位。这与[中断引脚判据](HumaDutPipelineZicsrPins.v) 检查最后一次有效更新等价。MIP 只涉及位 11、9、7，SIP 仅当 MIDELEG[9] 为 1 时涉及位 9。没有更新或最后一次更新恢复原值均可通过。未委托的 SIP 无需检查采样值。上述读回通过且满足 `PipelineZicsrPlain.direct` 时，#17–70 等价于正常许可与 SEIP 稳定。其他地址检查[逐地址可见位](HumaDutPipelineZicsrView.v)。MXL=2 时后者要求 DUT 读值为零。顶层 operation 已移除 ready 和 protected 前提。
- [SpecialWrite](HumaDutPipelineZicsrSpecialWrite.v) 处理 MSTATUS、SSTATUS、MISA、MEDELEG、MTVEC、MEPC、SEPC 的非零 rd 写入。联合读写条件只需常规写入判据和读值可见性。
- [LowWrite](HumaDutPipelineZicsrLowWrite.v) 将 MTVEC、MEPC、SEPC 非零 rd 的写入掩码条件缩至操作数的 bit1、低两位和 bit0 为零，清位指令自动满足。SEIP 稳定和读值可见性仍需满足。
- [MEDELEG 写](HumaDutPipelineZicsrDelegated.v) 直接检查保留位差异。CSRRSI、CSRRCI 无需检查保留位，CSRRWI 要求旧值与 0xffff4400 按位与为零。SEIP 与 MXL=2 的条件仍保留。
- [状态写入](HumaDutPipelineZicsrBlind.v) 区分 rd 为零和非零的 MSTATUS、SSTATUS 写，分别核对保留位、MPP、SD 等条件。[外部中断](HumaDutPipelineZicsrExtWrite.v) 将 MIP、SIP 写化为可见位和委托相关判据。
- [PlainWrite](HumaDutPipelineZicsrPlainWrite.v) 对 plain 集合内获准写的操作保留 SEIP 稳定。MXL=2 时，非零 rd 要求读值为零，rd=x0 只在置位或清位指令中要求源掩码覆盖旧值的置位。
- [只读操作](HumaDutPipelineZicsrReadOnly.v) 允许旧写请求重放。旧写口未使能时只需 SEIP 稳定。使能时按命中寄存器检查实际变化，分别覆盖[普通寄存器](HumaDutPipelineZicsrBankRead.v)、[异常寄存器](HumaDutPipelineZicsrReadTrap.v)、[状态和中断使能](HumaDutPipelineStaleMasks.v)及[中断挂起位](HumaDutPipelineZicsrReadPending.v)。写回相同值不会因缓冲未清而被排除。
- [M 态写入](HumaDutPipelineZicsrMachine.v) 覆盖 MSCRATCH、SSCRATCH、STVEC、SATP、MCAUSE、MTVAL、SCAUSE、STVAL、MIDELEG 和 [MIE、SIE](HumaDutPipelineZicsrEnable.v)。合法 RV32IM 前缀上，选中无陷阱的候选写且满足 width 时，71 项通过等价于无中断漏报且 SEIP 稳定。CSRRW、CSRRWI 写 x0 目的时免除位宽条件。
- [无陷阱退休的拒绝路径](HumaDutPipelineZicsrRetire.v) 由 denied 直接判定。若访问被拒、取指不接受或发生中断漏报，无需提供地址表成员、PTW 历史、读值或写操作数证据，即可证明 71 项不能全部通过。hart_write 将此结论用于 MHARTID 写。两者均未判定从复位的可达性。
- [M 态 MISA 写入](HumaDutPipelineZicsrMachine.v) 的 misa 定理仅用当前旧值检查位宽和保留位，非零目的要求旧值 bit 29–26 为零。此时 71 项通过等价于无中断漏报、SEIP 稳定且写结果等于旧 MISA。写入改变值的情况也进入判定。
- [MSTATUS、SSTATUS](HumaDutPipelineStatusWrite.v) 的 #33 和别名 #49 归约到[掩码比较](HumaDutPipelineStatusDelta.v)。分别比较两端写入后 `0x8001e851` 和 `0x80018811` 覆盖的位。对读改写，写口证明无需假设被掩掉的旧位相等。目的非零时的写回由 returned 独立判定。
- [MEDELEG](HumaDutPipelineZicsrDelegate.v) 比较写结果和旧值的 `0xffff4400` 位。[MTVEC](HumaDutPipelineZicsrVector.v) 只比较 bit 1。[EPC](HumaDutPipelineZicsrEpc.v) 写入判据已移入结论。MEPC 的低两位须保持，SEPC 的最低位须为零，且仅在 72518 有效、操作读取旧 bit 1 时要求旧 bit 1 为零。
- [MIP/SIP 写入](HumaDutPipelineZicsrPending.v) 在引脚 6 有效时分别比较引脚 5 与写结果或旧信号 235487 的 bit 9。

| 入口 | 适用范围与结论 |
|---|---|
| [PipelineRetirement.early](HumaDutPipelineRetirement.v) | 从初态算起 k ≤ 20，满足 program 时，71 项通过当且仅当选中事件没有列出的 mismatch。无需 LDQ 历史排除。 |
| [ProofScope.unbounded](HumaDutProofScope.v) | 任意长度，在每拍 controls 成立时，直接推出该拍所有非 pending 端口通过。无需 Load 响应数据证据或 LDQ 历史排除。 |
| [ProofScope.checked_prefix](HumaDutProofScope.v) | k ≤ 55，合法执行且每拍都满足 scope，推出 0 至 k 的每拍 71 项通过。编号表示时钟索引，包含复位与无退休拍。 |
| [ProofScope.safety](HumaDutProofScope.v) | 任意长度，合法轨迹满足 RV32IM 范围且每拍满足 scope 时，全部 146 项在整个前缀成立，当且仅当每拍均无下述适配器冲突，且同代次回绕候选所涉及的端口通过。包含复位与空闲拍。 |
| [ProofScope.run](HumaDutProofScope.v) | 任意长度，逐拍满足 scope 时，推出全前缀 71 项通过，或给出一个具体未排除的同代次冲突候选。后者只能出现在 k ≥ 56，并不等于当前指令真的失配。 |
| [PipelineClosure.exact_step](HumaDutPipelineClosure.v) | 对匹配到的退休路径逐项给出完整 checker 的充要条件。不同拍可以使用不同路径，包括有翻译记录的 Sv32 指令。 |

`scope` 的第一条路径使用 [program 与 exclusions](HumaDutPipelineRetirement.v)。中断直接按 taken 判定。普通拍需要 RV32IM 范围、节点 89879 为零、中断仲裁许可、直接取指以及受支持的整数、控制流或访存指令。直接访存另需数据侧直通，M 态仍检查有效数据特权级。对齐 Load 还需要 rd 为零、已支持的设备字读或物理响应数据证据。这里没有把所有 CSR、FENCE.I 或同步异常归入普通整数类。

第二条路径 `routed` 必须提供一个实际构造的 [path](HumaDutPipelineClosure.v) 及其固定结论。Sv32 保留相应的取指或数据 PTW 记录义务。访存可用 [PulseEvidence](HumaDutPipelinePulseEvidence.v) 限制到实际唤醒版本。[PulseFinal](HumaDutPipelinePulseFinal.v) 证明了 Load 的最后写回及配对地址生成的唯一性。[PulseStore](HumaDutPipelinePulseStore.v) 给出 Store 的唯一分配拍及最后地址、数据源选择。对未能证明的数据、翻译和历史条件，不能直接选取这条路径。

第三条路径 `walked` 将 [Sv32](HumaDutPipelineTranslated.v) 接入同一退休证明。它适用于选中的普通整数运算、分支、Load 和 Store，需要 RV32IM 范围、无冲刷、仲裁许可、[适用的取指和数据遍历记录](HumaDutPipelineWalk.v) 及精确的差异排除。访存还需数据侧权限，完整的 Load 检查还需与直接路径相同的响应证据。取指许可由有效槽的 ROB 无异常、FTQ 故障位一致性和遍历记录推出。[PipelineWalkStep](HumaDutPipelineWalkStep.v) 在证明中判定实际操作数和唤醒冲突，不要求调用方证明整个 LDQ 安静。与直接路径一样，只有关联到当前输入的异代次异值事件触发历史排除，同代次回绕保留检查。

[ProofScope.controls](HumaDutProofScope.v) 接受 [直通路径](HumaDutPipelineStable.v) 或上述带遍历记录的路径。中断排除 irq_gap 后，71 项全部通过。普通拍检查非 pending 端口时，不需要提供 Load 返回数据，也不限制 LDQ 历史。整数运算保留 #69、#70，分支保留 #24，Store 保留 #21 及 rs2 非零时的 #23，Load 保留 #19、#20 及 rd 非零时的 #69、#70。Store 的使能、宽度、掩码和对齐时的字节选通另有直接结论。完整 checker 通过与该拍所保留的端口通过等价。

[ProofScope.reduce](HumaDutProofScope.v) 独立处理适配器。[PipelineDiagnostics.gpr](HumaDutPipelineDiagnostics.v) 由架构寄存器映射和在途写回互斥性证明任意长度的 #112。这里 RV32IM 范围使用 `StqFastTypeQNoA.rv32im`，只限制相关入队请求的 opcode 不为 47。#113 按 [PipelineTrapTop.conflict](HumaDutPipelineTrapTop.v) 检查非中断冲刷时的 xRET 与取指、加载、存储页故障之一或非法指令重叠，以及模式 2 的 ECALL。其余诊断未作为 mismatch 排除。

[PipelineFtqFault.ports](HumaDutPipelineFtqFault.v) 覆盖 #80–111 全部 32 项。[PipelineLanes.ports](HumaDutPipelineLanes.v) 证明每槽的有效位、退休 PC 和行内偏移。对故障位，先由 [前端有效槽的逻辑与](HumaDutPipelineFrontFault.v) 和 [取指 FIFO 及停顿保持](HumaDutPipelineIqFault.v) 证明每槽对应的页故障值，再核对 [IB 旁路及 64 行存储](HumaDutPipelineIbFault.v) 与 [译码到 ROB 的传递](HumaDutPipelineRobFault.v)。[PipelineExtend.extend](HumaDutPipelineExtend.v) 保留到当前拍为止的全部输入和状态，只在下一拍选择所需槽。这一步不要求选择器对未来状态无影响。

适配器共 75 项。合法轨迹已推出 17 项，在 RV32IM 范围内再推出 32 项 FTQ、#112 和 16 项访存就绪，共 66 项。其余 9 项已证明精确的失败条件。[PipelineDiagnostics.adapter](HumaDutPipelineDiagnostics.v) 证明全部适配器检查通过等价于没有跨拍行尾截断、同拍行尾截断或 #113 陷阱冲突。该定理不要求指令路径 scope，也不要求预热。

[#71 跨拍](HumaDutPipelineCrossLine.v) 由上次退休的最后一槽衔接当前首槽，允许中间有任意多个空闲拍。[全冲刷](HumaDutPipelineLastFlush.v) 和[分支恢复](HumaDutPipelineCrossRefetch.v)直接证明恢复 PC 一致。[无恢复路径](HumaDutPipelineAdjacentContinuity.v)复用同拍证明的两包取指关系。跨拍按实际 FTQ 写入拍区分代次。失败当且仅当复位已解除、首槽有效且有上次退休记录，上次退休无全冲刷和分支恢复、预测不跳转、末槽 PC 行内偏移超过 60，当前指令位于包首。

[#73–79](HumaDutPipelineAdjacentContinuity.v) 的 `ports` 对每一槽给出充要条件。失败要求复位已解除、下一槽有效、跨 FTQ 包、无后端误预测恢复、当前槽预测不跳转，且当前 PC 在 64 字节缓存行内偏移为 61、62 或 63。顶层用 [line_conflict](HumaDutPipelineDiagnostics.v) 精确标出这七项的失败情形。其他情况下，七组地址比较已由电路证明。

- [同包](HumaDutPipelineAdjacentAcross.v) 由连续译码位置与 [ROB 恢复仲裁](HumaDutPipelineAdjacentHit.v) 推出相邻 lane 和顺序 PC。
- [后端恢复](HumaDutPipelineAdjacentRefetch.v) 证明下一包首地址等于实际冲刷拍的恢复 PC。取指地址 FIFO 满时，恢复 PC [多保持一拍](HumaDutPipelineFrontRefetch.v)。
- [正常跨包](HumaDutPipelineAdjacentContinuity.v) 证明下一包首地址等于当前包的 FTQ 目标。前端纠正时走重取路径，其余情况下利用 [BPU 两级寄存器](HumaDutPipelineFrontBpuOrder.v) 和 [PTAB 入队次序](HumaDutPipelineFrontPush.v) 证明目标保持。[行尾截断](HumaDutPipelineFrontSeq.v) 覆盖未对齐 PC 和 32 位地址回绕。

[PipelineDiagnostics.memory_ports](HumaDutPipelineDiagnostics.v) 对任意合法的 RV32IM 前缀直接证明全部 16 个访存就绪端口。编号为 115、117、…、145。这个结论不要求先证明 PC 连续性，也不依赖退休路径的 scope、回绕排除或深度上界。

- [Store](HumaDutPipelineStoreDone.v) 由槽位提交及许可推出环内位置、请求完成和数据条件。[分派代次](HumaDutPipelineStoreGeneration.v) 覆盖 ff14，[页故障](HumaDutPipelineStorePf.v) 和[提交区间](HumaDutPipelineStoreCommit.v) 分别覆盖 ff13 和 ff1。对未提交行排除普通缓存与 MMIO 发射后，归纳得到 ff5 为零。
- [Load](HumaDutPipelineLoadComplete.v) 从[分派历史](HumaDutPipelineLoadGeneration.v) 和 [ROB 代次](HumaDutPipelineRobGeneration.v) 恢复行所有者。[MMIO](HumaDutPipelineLoadDeviceSeen.v) 可在当拍给出数据。其余路径合并状态 6、9、10，在[连续等待区间](HumaDutPipelineLoadEntry.v) 中追溯最近的数据采样。缓存命中直接采样，[L2 直接写回](HumaDutPipelineLoadEntryPf.v) 缺数据会与已证的无页故障矛盾。[唤醒网络](HumaDutPipelineLoadWakeSet.v) 的 64 行各 5 级选择都保持写回位与结果有效位相等，[采样使能](HumaDutPipelineLoadWakeCapture.v) 随之成立。

[PipelineLoadReady.decoded](HumaDutPipelineLoadReady.v) 从有效 Load 的 ROB 类型、无陷阱状态和分派历史推出操作码。写回存在性和无页故障证明只用这些事实，无需另行提供无冲刷、仲裁许可或合法 funct3 条件。

在 `scope` 内，[ProofScope.selected_check](HumaDutProofScope.v) 将 71 项的剩余检查限制为当前消费者命中同代次回绕候选时的 `pending` 端口。在 `ProofScope.safety` 中，该义务只在 r ≥ 56 时出现。无回绕候选的拍直接通过。此结论仍需 `scope`，包括适用的指令路径、数据或翻译证据及精确排除条件。

## 断言计数与状态

原始 `CheckerWithAction.sv` 有 **71 个断言位置**，按源文件顺序从 0 编至 70。[转换器](../scripts/huma_convert.py) 核对源文件行号集合和每行的实例数。[Safety.checker_part](HumaDutSafety.v) 证明整机端口表的前 71 项正好对应这些位置。下表的编号仅指原 checker。

[CheckerOnly.check](HumaDutCheckerOnly.v) 是单独检查这 71 项的入口。[CheckerOnly.execution](HumaDutCheckerOnly.v) 从合规初态和输入给出执行，再将检查约束限制到实际退休事件。正常提交仍需满足 `requirements` 中的指令与执行历史条件。中断可用单独的充分条件。复位拍至随后第五拍，`reset_window` 直接给出 71 项成立并证明没有活动的 checker 槽。这部分不能计作指令执行覆盖。

另有 **75 项适配器自检**，来自三个接线文件。八槽循环在展开后分别计数。

| 来源 | 检查 | 数量 |
| --- | --- | ---: |
| [huma_pc.svh](../verification/rtl/huma_pc.svh) | 跨拍 PC、冲刷掩码和 7 个相邻槽 | 9 |
| [huma_fetch.svh](../verification/rtl/huma_fetch.svh) | 每槽核对取指有效位、PC、行地址和页故障 | 32 |
| [huma_action.svh](../verification/rtl/huma_action.svh) | GPR 和 CSR 一致性，另有每槽 4 项访存检查 | 34 |

这 75 项用于检验接线能否重现 DUT 状态。全局复检报告中的模块数和库数均为构建统计，不计入断言数。

[重复加载应答](HumaDutNpcDeepLdIqLsuStableData.v) 在无原子指令、同一 ROB 项未重新分配且两次均有内存结果时，证明两次响应使用同一 LDQ 项，之间没有页故障。在末拍无违例时，第二次读到首拍保存的数据。首拍物理数据与最终写回值的一致性仍需单独证明。

[DIV 末端转发](HumaDutPipelineWakeFinal.v) 通过 [ROB 年龄与分支掩码](HumaDutPipelineWakeYoung.v) 排除唤醒当拍的取消。[ROB 存活证明](HumaDutPipelineWakeSurvive.v) 用匹配的版本和保留记录推出下一拍仍在窗口，消去了 DIV 第 6、7 口相应的跨拍取消前提。

## 正常退休的共用入口

[PipelineNormal](HumaDutPipelineNormal.v) 在合法轨迹、实际退休、RV32IM 请求范围和 [普通入口条件](HumaDutOrdinaryEntry.v) 下，以同一个 ROB 来源指令选择整数计算、控制流或 Store。三类指令分别提供整数输入、分支读源或 Store 数据及地址的证据，具体见 `request`。这个入口不覆盖 Load、执行 CSR 指令、异常或中断。

| 入口 | 结论和额外条件 |
| --- | --- |
| `registers` | 对 #62–70 可独立调用。Store 和条件分支只需操作码。JAL 和合法 JALR 不需要分支操作数或链接写回前提。整数运算仅 #69–70 可能要求实际源的证据 |
| `passes_iff` | 给定 `request`，#0–1 和 #12–70 中只有 #37、#51 还需要 `CsrPathExact.required`，且这两项分别与该条件等价。该条件只限制本槽是本拍最后退休槽时的 CSR 变化 |
| `port` | 按编号调用，只有 #2–11 要求 `FrontTranslation.memory`，只有 #37、#51 要求上述 CSR 条件 |
| `checker` | 给定 `request` 和取指翻译证据，71 项全部成立当且仅当上述 CSR 条件成立 |

[PipelineNormalWalk](HumaDutPipelineNormalWalk.v) 进一步利用 [前端上下文保持](HumaDutFrontCarryRetired.v)。退休指令从取指到退休时的 SATP 和特权级一致。Bare 模式下无需提供翻译证据。M 态取指直通，在本入口支持的指令中仅 Store 需要再检查有效数据访问模式，MPRV 置位时使用 MPP。Sv32 路径仍要求实际页表来源、标签和可表示性，数据侧只在访存且非直通时需要翻译证据。

[PipelineDirect](HumaDutPipelineDirect.v) 在合法轨迹、实际退休和 RV32IM 范围内，用未冲刷、中断仲裁条件及 Bare 或 M 态取指推导参考侧取指成功。以下入口均保留这些条件。

- `priority` 对合法整数计算指令证明 #17–24 和 #62–68，不要求操作数来源或额外的无异常前提。#69–70 才使用去重后的来源证据，或由零目的、零源及消除移动等条件免除来源证明。
- `store_fault` 在数据直通时证明合法 Store 无异常等价于自然对齐，与 Store 队列数据来源无关。`store_bare` 还需对齐和 `PipelineStore.inputs`，即可将 71 项归结到 SEIP 差异的精确排除。`store` 支持 M 态取指且数据直通的情况。

[PipelineStoreFault](HumaDutPipelineStoreFault.v) 的 `ordinary` 对未冲刷且满足中断条件的有效退休证明 #25 通过等价于参考侧无异常。对上述直通 Store，`port` 将 #25 精确归结到自然对齐，`checker` 在给定 Store 输入证据时将全部 71 项归结到自然对齐和排除 SEIP 差异。

[PipelinePageReport](HumaDutPipelinePageReport.v) 用实际页表历史 `PipelineWalk.request` 覆盖 Sv32。仍要求合法轨迹、有效退休、RV32IM 范围、无冲刷和中断仲裁条件。

| 入口 | 充要条件 |
|---|---|
| `integer25` | 合法整数计算指令的 #25 等价于无取指故障 |
| `store25` | 合法 Store 的 #25 等价于无取指故障、自然对齐且数据访问获准 |
| `arithmetic`、`store` | 补齐相应指令的来源或队列输入证据后，71 项等价于上面相应的安全条件及排除 SEIP 差异 |
| `normal` | 给定普通指令请求证据后，71 项等价于 #25 通过及排除 SEIP 差异 |

若只关心退休槽捕获的 PTE，可以使用 [PipelineFetchReport](HumaDutPipelineFetchReport.v) 和 [PipelineSv32Store](HumaDutPipelineSv32Store.v)。在相同的轨迹、退休、指令范围、冲刷和仲裁条件下，`store25` 直接读旧状态的取指与数据各两级记录。数据访问按 MPRV、MPP 和 SUM 判定。这个入口无需页表历史，未证明 #2–11 所需的读地址和标签一致性。

- [PipelineStoreMasks.enable](HumaDutPipelineStoreMasks.v) 证明合法 Store 事件下 DUT 的写使能引脚为 1，无需先给出参考侧对齐和权限成功。比较两侧使能时仍需检查 #25。
- `PipelineSv32Store.priority` 在取指成功、自然对齐且允许写入时覆盖 #17–24 和 #62–70。#21 另需地址响应一致，#23 另需 rs2 为 x0 或数据来源证据。[PipelineStoreStrobe](HumaDutPipelineStoreStrobe.v) 用同一份地址响应证据推出队列物理地址对齐。
- [重复响应数据](HumaDutNpcDeepLdIqLsuPort.v) 可从第 14–17 口唤醒和首拍直接读取条件推出，首拍的直接路径选择仍有前提。

[PipelineStoreReport.priority](HumaDutPipelineStoreReport.v) 把 #17–25、#62–70 和实际 Store 写口合并。轨迹、退休、指令范围、冲刷、仲裁和合法 Store 条件同上。仅在取指成功、自然对齐且允许写入时要求地址响应和数据来源。给定这些证据后，全部列出的检查成立当且仅当这三个访问条件成立。物理写口包括使能、位宽、掩码、完整和截断的字节选通，以及按物理地址低位移位后的 32 位数据。数据等于参考 rs2 先按位掩码再移位的结果。rs2 为 x0 时无需数据来源证据。

[MemoryChecker.translated](HumaDutPipelineMemoryChecker.v) 统一普通 Load、Store 的全部 71 项断言。前提包括合法轨迹、退休事件、RV32IM 范围、无冲刷、中断条件、取指与数据翻译的 `PipelineWalk.request`、冲突条件 `LoadHazard.clean`。Load 在 `ready` 时另需数据源关系，Store 无此项。结论为全断言通过等价于对应访问的取指成功、自然对齐、页权限允许且没有 SEIP 差异。此定理不包含陷阱退休。

[MemoryChecker.direct](HumaDutPipelineMemoryChecker.v) 在 Bare 或 M 态取指且数据直通时将结论化简到自然对齐与 SEIP。Load 需要基址条件，rd 为 x0 或 MMIO 的 LW 可去掉响应值关系。其余 Load 由实际写回端口的 `transfer` 处理。[StoreChecker.with_lanes](HumaDutPipelineStoreChecker.v) 同时给出全 checker 和写口的使能、掩码、位宽、数据关系。`bare_no_kill` 在上述普通 Store 的 Bare 轨迹中只额外检查从第 8 拍到 j−12 的 LDQ 冲刷。

[PipelineStoreBoth.priority](HumaDutPipelineStoreBoth.v) 对基址 rs1 和写数据 rs2 使用同一个证明，检查实际唤醒时刻的并发写回。#21 已从 STA 发射、忙表和旁路推出基址读取路径，不再要求输入操作数相等。[TlbClosed.translated](HumaDutNpcDeepStaTlbClosed.v) 从实际响应、STQ 代际和同 ROB 排他性推出所需翻译记录关系。

[PipelineStoreWindow.all_modes](HumaDutPipelineStoreWindow.v) 同时覆盖直通和 Sv32。沿用上面的轨迹、退休和指令条件，在取指成功、自然对齐且许可写入时，下列范围得到 #17–25、#62–70 和写口使能、掩码、位宽与对齐数据。

- `first_cycles_all` 覆盖退休索引 j 小于 20 的任意 rs1、rs2。
- `zero_all` 覆盖两个源均为 x0 的任意 j。
- [StoreResidency.no_kill](HumaDutPipelineStoreResidency.v) 覆盖所有 LDQ 槽在 8 ≤ u ≤ j−12 没有 kill 的轨迹，无 j 上限。`draining` 允许 kill，只要求该范围内起始的每个八拍窗口中每个重试端口至少有一拍不等待。两者都能推出 `protected`，旧窗口由 [previous](HumaDutPipelineStoreWindow.v) 保留。
- `quiet` 也可由 `uniform` 证明。只在 17 ≤ p ≤ j−3，检查 WB3 同一活跃行的匹配端口是否实际给出了不同的 32 位写回值。多路同值不影响该条件。

[PulseRetire.store 和 load](HumaDutPipelinePulseRetire.v) 分别按最后一次 STA、STD 以及 Load 地址生成的实际时间窗口检查源版本。[PulseCheck.exact_check](HumaDutPipelinePulseCheck.v) 给出了布尔检测与对应逻辑条件的等价证明。逐拍扫描唤醒端口和 64 个 LDQ 槽，按每个槽的 ROB 编号、源物理标签及其持有区间筛选冲突。只要求实际相关脉冲通过。检测不通过时仍可走 [StoreBoth.pending](HumaDutPipelineStoreBoth.v) 的历史排除分支。该检查本身没有被假定为恒真。

[LoadGuarded.store](HumaDutPipelineLoadGuarded.v) 则按冲突来源组织证明。条件 `LoadHazard.clean` 将旧代次与当前代次混合的异值响应和同代次回绕分开。后者在 j ≤ 52 时由时序下界排除，更晚的同代次情况仍需证明数据一致。[protected_clean](HumaDutPipelineLoadHazard.v) 证明 `protected s (j+2)` 足以同时排除两者。这里多检查两拍，是为了覆盖紧邻退休的 Load 最终写回。

### 加载、地址翻译和写回

[PipelineSv32Load.load25](HumaDutPipelineSv32Load.v) 覆盖 LB、LBU、LH、LHU、LW。合法轨迹上，要求普通退休事件、RV32IM 范围、无冲刷和中断仲裁许可。#25 与取指许可、自然对齐、数据读许可三者同时成立等价。数据侧两级页表项取自退休槽记录。直通模式放行，开启翻译时 [translated](HumaDutPipelineSv32Load.v) 还需要有效特权级编码与模式对应。

| 加载断言 | 已有结论及剩余条件 |
|---|---|
| #17、#18、#21–25、#62–66 | [PipelineLoadReport.priority](HumaDutPipelineLoadReport.v) 给出与上述三条件的等价式。#21–23 依靠 Store 关闭时的保护条件。 |
| #19、#20 | [PipelineLoadPayload.priority](HumaDutPipelineLoadPayload.v) 另需最后一条写入加载报告的物理地址和位宽符合参考。可经 issued 从地址生成、队列分配和 funct3 来源推出。 |
| #67、#68 | [PipelineLoadAddress.registers](HumaDutPipelineLoadAddress.v) 由发射指令还原目的编号及写使能，证明查表用的故障位 7237 为零。 |
| #69、#70 | [PipelineLoadWrite.zero](HumaDutPipelineLoadWrite.v) 覆盖 x0。非零目标还需把实际写回数据与所选参考读数关联，见同文件 commit 的双向归约。 |

[PipelineLoadWrite.priority](HumaDutPipelineLoadWrite.v) 合并 #17–25 和 #62–70，仍保留表中的来源和数据条件。[组合检查](INVARIANTS.md#sv32-组合比较) 另测字节选择、符号扩展、MXR 与故障优先级。

[PipelineLoadChecker.port](HumaDutPipelineLoadChecker.v) 按断言编号单独列出条件。普通加载通过上述三个检查后，#0–1、#12–18、#21–68 中除 #37、#51 外的各项不再需要其他路径条件。[PipelineLoadCsr.bank](HumaDutPipelineLoadCsr.v) 对 #37、#51 给出与末槽 SEIP 采样条件的等价式，差异见 [SEIP](MISMATCHES.md#已有精确判据)。#2–11 需要取指和数据翻译记录的历史，#19–20 需要加载来源，#69–70 需要非零目的的数据。完整入口 checker 将三项剩余证明义务合并为 needs，尚未证明所有轨迹都满足它。反向的 necessary 不要求 needs。

[PipelineLoadPaths.checker](HumaDutPipelineLoadPaths.v) 将加载条件进一步归约到 [地址生成](HumaDutPipelineLoadAgRoute.v)、返回数据与取指翻译。已追到 64 个 LDQ 槽的[返回字选择](HumaDutPipelineLoadWordMux.v)和 [MMIO 节点 268370](HumaDutPipelineLoadDevice.v)，另证[对齐后提取](HumaDutPipelineLoadRealign.v)。仍需证明基址寄存器值、地址有效性、翻译匹配和实际写回数据来源。Store 的 [PipelineStoreEpoch.priority](HumaDutPipelineStoreEpoch.v) 将非零 rs2 的写回竞争进一步限制到具体的响应历史，仍保留地址和竞争条件。

[PipelineLoadOperand.reduce](HumaDutPipelineLoadOperand.v) 将四路 AG 基址读口追到重命名表和 PRF 旁路。读使能和唤醒证据已从解码、分派和 IQ 驻留历史推出，与 Store 共用操作数读取引理。此接口的 RV32IM 条件覆盖到 `S j`，比旧接口多一拍。非零物理标签仍需排除相关写回的版本冲突（`PipelineStoreBoth.pending`）。[LoadPf.clean](HumaDutPipelineLoadPf.v) 从普通退休及最终写回见证推出该槽无页故障，再由 [LoadReturned.valid](HumaDutPipelineLoadReturned.v) 推出物理地址有效。

[LoadWindow.priority](HumaDutPipelineLoadWindow.v) 将 #17–25、#62–70 合并归约到 `safe`。其底层输入包括最终写回见证、上述版本条件和映射关系。四个 Load 翻译端口的实际响应归属及记录保持已由 `mapped_pending` 接回。仅在 rd 非零时还要把 [LoadChosen.data](HumaDutPipelineLoadChosen.v) 选定的响应值关联到退休读数。[LoadPfFinal.complete](HumaDutPipelineLoadPfFinal.v) 从普通 Load 退休推出最终写回存在。[LoadRetired](HumaDutPipelineLoadRetired.v) 的 `supplied_all` 同时处理直通和 Sv32，要求 `safe` 以及 `quiet` 或 rs1 为 x0。`reads` 在 `safe` 下给出 #17–25、#62–68。`discard` 在 rd 为 x0 时扩展至 #70。`checker` 还涉及取指翻译存储器、非零目的寄存器的响应值与 CSR 条件。[LoadGuarded.priority](HumaDutPipelineLoadGuarded.v) 在直通和 Sv32 模式下用上述 `clean` 条件同时消去基址和最终写回的重复响应条件。非零 rd 的剩余条件是 [PhysicalData.matches](HumaDutPipelineLoadPhysicalData.v)，核对实际写回数据源和字节提取结果。MMIO 的 LW 已由 `device_word` 单独证明。另见[异值写回见证](MISMATCHES.md#ldq-retry-冲刷后旧命中与新命中同时写回)。

[PipelineLoadLane.selected 和 shift](HumaDutPipelineLoadLane.v) 将参考读数据输入 103971 追溯到退休报告的位 6 至 37，并验证 7232 的右移量由加法器节点 212477 的最低两位乘 8 得到。[PipelineLoadEffective.effective](HumaDutPipelineLoadEffective.v) 在上述普通加载条件下证明 212477 与 212615 相等，并还原为源寄存器版本值加立即数，结果按 32 位回绕。[PipelineLoadPhysical.address](HumaDutPipelineLoadPhysical.v) 再按直通、4 KiB 或 4 MiB 组合物理地址。

[PipelineLoadValue.exact_report](HumaDutPipelineLoadValue.v) 将来源和非零目的数据两项条件等价地归到同一次最后报告。它用实际接线证明 LB、LH、LW、LBU、LHU 的字节选择及扩展规则。[PipelineLoadPaReport.origin](HumaDutPipelineLoadPaReport.v) 可从同槽地址生成事件、func3 及最后一次有效翻译推导报告地址与位宽。尚需把这些事件与退休指令对应，并证明报告返回字经扩展后等于物理寄存器实际写回值。

[PipelineLoadWord.commit](HumaDutPipelineLoadWord.v) 从四个加载报告写口的选择器追到实际 LDQ 行的原始返回字，并将寄存器提交条件化为该字按有效地址取数、扩展后与 PRF 读数相同。最后一次报告的 ROB 编号一致已证，非零目标的数据等式仍需证明。

[PipelineStoreStall.priority](HumaDutPipelineStoreStall.v) 使用实际 DTLB 返回路径。#21 要求最后一次有效查询的虚拟地址、直通选择以及翻译时的页大小与页号对应参考。#23 对非零源版本仍需排除指定重叠历史。[NpcDeepStaTlbOperand.passes](HumaDutNpcDeepStaTlbOperand.v) 进一步证明三路 Store 查询及其反馈和重放使用的地址可追到发射端操作数，且在该 ROB 项连续存活期间翻译模式保持。仍需关联基址、位移和页表历史。

全冲刷后旧请求在端口 14、15、16 等待时，至少连续 6、3、2 拍同一行填充占用。端口 17 需同时考虑共享请求。[PipelineWriteEpisode.classify](HumaDutPipelineWriteEpisode.v) 包括分支恢复后的存活请求，并保留异值写回分类。

[LDQ-RETRY](MISMATCHES.md#ldq-retry-冲刷后旧命中与新命中同时写回) 记录了加载队列冲刷后复用同一行的双写回。运行 `bash scripts/huma_retry_test.sh` 可复现四组对照。[PipelineWriteFault.compare](HumaDutPipelineWriteFault.v) 单独处理新旧命中并存的情形，[PipelineEpochWrap.classify](HumaDutPipelineEpochWrap.v) 对剩余异值冲突证明，两次发射来自不同物理存储体，且同一 LDQ 行的四位代次至少回绕一周，每一周至少间隔 32 拍。[PipelineEpochForty.classify](HumaDutPipelineEpochForty.v) 将该下界提高到 40 拍，每周还需有至少 13 个不同周期发生同存储体竞争、填充冲突或端口 17 共享。该条件尚不能排除长时间阻塞。

[PipelineStoreResource.priority](HumaDutPipelineStoreResource.v) 将 #21 的地址义务限定到实际选中的成功 DTLB 响应。每条 Store 只检查最后一次 STA 之后、退休之前的最后一条成功响应。参考侧由 [PipelineStorePhysical.address](HumaDutPipelineStorePhysical.v) 从架构源操作数和立即数恢复虚拟地址。直通时直接使用该地址，4 MiB 页保留低 22 位，4 KiB 页保留低 12 位，其余位来自同一退休槽捕获的叶 PTE。[三路 DTLB](HumaDutNpcDeepStaTlbReply.v) 在直通时使用实际请求，在翻译时使用命中或页表遍历选出的地址。两侧的请求归属和映射一致性仍待证明。

对 #23，若同名非零物理标签出现异值写回，[PipelineWriteResource.compare](HumaDutPipelineWriteResource.v) 给出两个同时返回的请求在各自发射时的物理地址位 9 至 6 必须不同。沿冲突历史追溯到首次同编号重叠，清除至重新分配至少 5 拍，重新分配至对应 PL12 至少 3 拍。全局冲刷时还需满足 `q < 6 × (t − u − 4)`，其中 q 是从零开始的 LDQ 编号，u 和 t 分别为冲刷拍和重新分配拍。若是分支清除，则计数只包含该行和较低编号的空行。这些时间约束作用于最早的冲突，不要求最后返回的两个请求就是最早的两次发射。

[PipelineStoreCancel.priority](HumaDutPipelineStoreCancel.v) 使用 [最早冲突的回溯证明](HumaDutPipelineWriteDescent.v)。首次同号重叠之前若出现匹配响应，可追溯到更早的重叠，因此最早冲突必经清除和重分配。清除由全局冲刷或分支误预测引起，后一种情况要求对应的分支掩码位在旧发射时已置位，且在此期间从未被清除。[PipelineWriteCancel.compare](HumaDutPipelineWriteCancel.v) 还要求清除至重分配至少四拍，重分配至新请求的 PL12 至少三拍，且同编号的缓存重试一直存在。这是异值写回必须满足的条件，尚未证明所有合法轨迹都能排除此情形。

[PipelineStoreInterleave.priority](HumaDutPipelineStoreInterleave.v) 把 Store 联合定理中非零 rs2 的证明义务缩小到 [两次发射之间的事件](HumaDutPipelineWriteInterleave.v)。对合法且未使用原子指令的轨迹，若同拍同名的两个非零物理标签写回不同值，则两次发射必占用同一 LDQ 行。第一次发射在下一拍进入 PIPE，PL12 的代次与该行相同，L2 决策为 DCW。两次发射之间最早的匹配响应或重新分配事件只能是以下两种情况之一。

- 该行接受了响应，至少一个响应端口的编号和代次匹配。这里没有推出所有响应口的代次都匹配。
- 该行被重新分配，之前必有该行的 kill 信号。[等待状态转移](HumaDutPipelineWriteWindow.v) 和 [空行分配约束](HumaDutPipelineWriteKilled.v) 先推出 kill 或复位，再由 [请求连续驻留](HumaDutPipelineWriteSteady.v) 排除复位。

联合定理保留成功时的地址响应条件，并在非零源版本的相关唤醒位置要求排除上述交错。缓存局部模型的反例见 [筛选记录](INVARIANTS.md)。这些条件没有作为全局假设加入。

[PipelineStorePending.priority](HumaDutPipelineStorePending.v) 从实际唤醒追溯到缓存重试，使用截至 S j 的 RV32IM 范围。[PipelineLoadPending.exclusive](HumaDutPipelineLoadPending.v) 证明正拍的 L1 同编号来源唯一。新请求由 [AG 发射互斥](HumaDutPipelineAgUnique.v) 保证，另有 [RP 常驻归纳](HumaDutNpcDeepLdIqRpResident.v) 和 [AG/RP 互斥](HumaDutNpcDeepLdIqRpUnique.v)。WB3 对应的发射拍严格大于零，由 `PipelineLoadPending.prior` 证明。

对非零物理版本，尚需在匹配唤醒、ROB 编号和 WB3 行上排除 [pending](HumaDutPipelineWriteOverlap.v)。两路应答来自不同端口，追溯到不同拍的同编号发射，且期间各自持续被拒绝或暂存。该条件在证明中作为待证前提保留，没有登记为硬件差异。[PipelineLoadPending.compare](HumaDutPipelineLoadPending.v) 还证明同名非零标签的两个生产者若写回值不同，必有上述历史。该结论没有要求调用者预先证明 pending 不成立。

旧入口 `PipelineStoreReport.wake` 使用 [PipelineStoreUnique.inputs](HumaDutPipelineStoreUnique.v)，要求 [L1 唯一性及无双缓存应答](HumaDutPipelineLoadUnique.v)。[PipelineLoadRetry.reduce](HumaDutPipelineLoadRetry.v) 把双应答缩小到至少一路来自缓存重试选择的情况。

[PipelineWakeStore.issued](HumaDutPipelineWakeStore.v) 给 #23 的 `PipelineStore.supported` 增加了从实际唤醒历史恢复 rs2 的路径。对于非零物理版本，需要覆盖退休边界的无原子指令范围，且对所追踪的 LSU 应答证明 [permitted](HumaDutNpcDeepLdIqLsuConsistent.v)。它只约束匹配的已发出 LDQ 项处于 WB3 的情形。第 0–3、14–17 口以及早于分派的写回都可使用该路径。

[PipelineWriteEvidence.compare](HumaDutPipelineWriteEvidence.v) 从同一拍两个同名、非零物理标签的生产者推出同一 ROB 编号。在合法且无原子指令的轨迹上，若两值不同，必须有一项 WB3，前一拍对应两个直接完成、直接完成与缓存应答混合，或两个缓存应答。[PipelineWriteMixed.decision](HumaDutPipelineWriteMixed.v) 进一步证明混合情形的队列决策必须是 DCW。这里没有假定同名写回一定相等。

以下示例检查 Store 事件与写使能、整数 nextPC 和 JALR 寄存器写回。JALR 目标地址的验证还需要第一源，见后文的分支入口。

```coq
Section LinkExample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) (fst(s j)) i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem load_checker :
 Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 LoadHistory.loads (LoadHistory.key x)=true ->
 (PipelineLoadChecker.ready env s j -> PipelineLoadChecker.needs env s j) ->
 (PhysicalChecker.checked (fst(s(S j))) <-> PipelineLoadChecker.ready env s j).
Proof. intros F I K. exact (PipelineLoadChecker.checker _ _ _ _ L E N F I K). Qed.
Theorem load_priority :
 Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 LoadHistory.loads (LoadHistory.key x)=true ->
 (PipelineLoadReport.safe env s j -> PipelineLoadPayload.origin env s j) ->
 (PipelineLoadReport.safe env s j -> PipelineLoadWrite.value env s j) ->
 ((forall n,(17<=n<=25 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n) <->
   PipelineLoadReport.safe env s j).
Proof. intros F I K. exact (PipelineLoadWrite.priority _ _ _ _ L E N F I K). Qed.
Theorem store_resource : StqFastTypeQNoA.rv32im s (S j) ->
 Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 (PipelineStoreReport.safe env s j -> PipelineStoreResource.translation env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreResource.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof. intros R F I K. exact (PipelineStoreResource.priority _ _ _ _ L R E F I K). Qed.
Theorem store_pending : StqFastTypeQNoA.rv32im s (S j) ->
 Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 (PipelineStoreReport.safe env s j -> PipelineAddress.response_ok env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStorePending.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof. intros R F I K. exact (PipelineStorePending.priority _ _ _ _ L R E F I K). Qed.
Theorem store_report : Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 (PipelineStoreReport.safe env s j -> PipelineAddress.response_ok env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> PipelineStoreUnique.inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof. intros F I K. exact (PipelineStoreReport.wake _ _ _ _ L E N F I K). Qed.
Theorem store_event : Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 (PhysicalEvent.passes (fst(s(S j))) 25 <->
 PipelineFetchReport.accepts (fst(s j)) i=true /\ FaultData.aligned (fst(s(S j))) /\
 PipelineSv32Store.permit (fst(s j)) i=true).
Proof. intros F I K. exact (PipelineSv32Store.store25 _ _ _ _ L E N F I K). Qed.
Theorem store_enable : Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true -> DutTrace.signal (fst(s(S j))) 103987 1 1.
Proof. intros F I K. exact (PipelineStoreMasks.enable _ _ _ _ L E N F I K). Qed.
Theorem store_next : Bus.word (fst(s j)) 89879=0 -> IrqWinner.admits (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 PipelineFetchReport.accepts (fst(s j)) i=true -> FaultData.aligned (fst(s(S j))) ->
 PipelineSv32Store.permit (fst(s j)) i=true -> PhysicalEvent.passes (fst(s(S j))) 24%nat.
Proof.
 intros F I K V A D. refine (PipelineSv32Store.priority _ _ _ _ L E N F I K 24%nat V A D _ _ _);lia.
Qed.
Theorem integer_next : PipelineDirect.entry (fst(s j)) ->
 GprPositiveLookup.encoding x -> PhysicalEvent.passes (fst(s(S j))) 24%nat.
Proof.
 intros B K. refine (PipelineDirect.priority _ _ _ _ L E N B K 24%nat _ _).
 - lia.
 - intro H. lia.
Qed.
Theorem store_alignment : PipelineDirect.entry (fst(s j)) ->
 StqProtocol.stores (LoadHistory.key x)=true ->
 StqStaMode.direct (fst(s j))=true ->
 (PhysicalEvent.passes (fst(s(S j))) 25 <-> FaultData.aligned (fst(s(S j)))).
Proof. intros B K D. exact (PipelineStoreFault.port _ _ _ _ L E N B K D). Qed.
Theorem translated_store : Bus.word (fst(s j)) 89879=0 ->
 IrqWinner.admits (fst(s j)) -> PipelineWalk.request env s j i x ->
 StqProtocol.stores (LoadHistory.key x)=true -> PipelineStore.inputs env s j i x ->
 (PhysicalChecker.checked (fst(s(S j))) <->
   FaultStore.safe (fst(s j)) (fst(s(S j))) i /\ ~KnownMismatch.seip env s j i).
Proof. intros F I W K U. exact (PipelinePageReport.store _ _ _ _ L E N F I W K U). Qed.
Hypothesis C:OrdinaryEntry.clear (fst(s j)) (fst(s(S j))).
Theorem jalr_registers : x mod 128=103 -> LoadHistory.funct3 x=0 ->
 forall n,(62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros J F n B. refine (PipelineNormal.registers _ _ _ _ L E N C n B _).
 right. right. left. right. exact (conj J F).
Qed.
Theorem priority_ports : PipelineNormal.request env s j i x ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros D n B. apply (PipelineNormal.port _ _ _ _ L E N C D n);lia.
Qed.
Theorem nonterminal : PipelineNormal.request env s j i x ->
 FrontTranslation.memory env s j -> RobSpan.count (fst(s j))<>S i ->
 PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros D Memory More. apply (proj2 (PipelineNormal.checker _ _ _ _ L E N C D Memory)).
 intro Last. contradiction.
Qed.
Theorem bare_nonterminal : PipelineNormal.request env s j i x ->
 PipelineWalk.bare (fst(s j)) -> RobSpan.count (fst(s j))<>S i ->
 PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros D B More. apply (proj2 (PipelineNormalWalk.bare _ _ _ _ L E N C D B)).
 intro Last. contradiction.
Qed.
Theorem bare_with_exclusion : PipelineNormal.request env s j i x ->
 PipelineWalk.bare (fst(s j)) -> ~KnownMismatch.seip env s j i ->
 PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros D B A. exact (proj2 (KnownMismatch.bare _ _ _ _ L E N C D B) A).
Qed.
End LinkExample.
```

## 正常控制流的证明入口

[CheckerOnly.requirements](HumaDutCheckerOnly.v) 可选择 [PipelineControl.report](HumaDutPipelineControl.v) 或 [PipelineFlow.report](HumaDutPipelineFlow.v)。两条路径只适用于有退休事件、满足 RV32IM 请求范围、无陷阱、满足中断仲裁且节点 89879 为零的控制流指令。

| 检查 | 已推导的结论 | 仍需提供 |
| --- | --- | --- |
| #24 | `PipelineControl.next` 从实际分支类型进入 [PipelineBranch.checker24](HumaDutPipelineBranch.v)。JAL 的有效性和操作数条件由电路推出 | 使用 `PipelineFlow` 时自动推出 LDQ 隔离。JALR 和条件分支需合法 funct3，可用 PipelineBranchRoute 从实际发射口的旁路条件推出操作数一致 |
| #62–68 | `PipelineControl.registers` 覆盖两个源寄存器、写使能和目的地址。[PipelineJump.address](HumaDutPipelineJump.v) 同时证明 DUT 和参考译码的目的地址等于指令的 rd | 上述路径条件。无需写回值 |
| #69–70 | [PipelineNoWrite.checked](HumaDutPipelineNoWrite.v) 处理条件分支和 Store。[PipelineJump.commit](HumaDutPipelineJump.v) 处理 JAL 和 JALR | PipelineFlow 路径已从电路推出非零 rd 的读回值，无需另给写回条件 |
| 全部 71 项 | `PipelineControl.checker` 合并访存、寄存器、下一 PC 与正常提交证明 | 还需 `FrontTranslation.memory` 以及 `CsrPathExact.required` |

[PipelineFlow.priority](HumaDutPipelineFlow.v) 统一处理 #17–24 和 #62–70。普通入口采用 `OrdinaryEntry.clear`，要求节点 89879 和 99521 为零并满足 `IrqWinner.admits`。下列结果可分别使用。

- [PipelineLink.registers](HumaDutPipelineLink.v) 只检查 JAL、合法 JALR 的 #62–70。它独立于 LDQ 隔离、分支目标及发射操作数。对 #62–68 或 rd 为 x0 的跳转，不需要返回地址的生产者证明。仍需合法轨迹、退休事件、RV32IM 请求范围、无陷阱和中断仲裁。
- [PipelineLink.mask](HumaDutPipelineLink.v) 用跳转类型 1、2 和 [移动消除只可能对应类型 3](HumaDutCsrPathIqMoveType.v) 证明分配包的整数执行等待位。非零 rd 路径可由 [整数加法器](HumaDutUpperExecution.v) 推出 PC 加 4，[PipelineDestination.nonzero](HumaDutPipelineDestination.v) 用 rd 非零和非原子请求范围内已证的空闲表不变量证明物理标签非零。[PipelineLinkGrant.issued](HumaDutPipelineLinkGrant.v) 已对实际分配及六路整数授权证明两个输入，发射 PC 对应退休 PC，包内 75 位起的 32 位立即数等于 4。[PipelineLinkWidth.fixed](HumaDutPipelineLinkWidth.v) 复用 FTQ 的最后一次写入，证明重命名读取的压缩位为零，支持跨拍保持。[PipelineLinkReturn.producer](HumaDutPipelineLinkReturn.v) 由实际发射包控制、保持区间和写回选择推出加法结果及写许可。DUT 在 `dispatch_decompose.sv` 中将写回和跳转分别送往整数队列与分支队列。
- [PipelineFlow.control](HumaDutPipelineFlow.v) 从退休来源推出条件分支不跳转时的指令长度条件。条件分支只需实际比较结果与参考比较结果一致，JALR 只需第一源一致。JAL 两者均免，见 `PipelineFlow.jal`。

[PipelineFlow.automatic](HumaDutPipelineFlow.v) 在合法轨迹和非原子请求范围内推出 LDQ 隔离所需的 `NpcDeepLdDefer.local`。调用者无需为单独的清 pending 事件提供 ROB 代次或互斥证据。推导涉及三步。

1. [PipelineRecovery.ticket](HumaDutPipelineRecovery.v) 从六路整数端口反查发射。ALU 用保持位及分支掩码，CSR 用串行指令始终在 ROB 队首的性质，MUL 用两拍时序，DIV 按实际接收和忙区间证明保留。各路径允许的停顿长度不同。
2. [HeldCover.combined](HumaDutStqFastTypeQBHeldCover.v) 按时钟归纳，只使用更早的写回证据。结合 [LdIqEarlier.origin](HumaDutNpcDeepLdIqEarlier.v) 排除重复返回，并证明响应与发射之间没有重分配同一 ROB 项。[PipelinePending.combined](HumaDutPipelinePending.v) 同时给出整数队列和 Store 数据源所需的历史性质。
3. [LdIqPicker.picker](HumaDutNpcDeepLdIqPicker.v) 从 64 位空行掩码证明八个分派端口选择不同的空行。[LdIqHistory.once](HumaDutNpcDeepLdIqHistory.v) 用消费位排除重复发射。结合整数侧的历史，排除同一代指令既占用 LDQ 又由整数端口清除等待位。

### JAL 的调用示例

以下示例沿用 `PipelineFlow` 的导入，并加载 `HumaDutPipelineFlow` 和 `HumaDutCheckerOnly`。对任意 rd，普通 JAL 在给定的退休事件、请求范围和清空条件下直接满足 #17–24 与 #62–70。检查全部 71 项还需取指翻译和 CSR 条件。

```coq
Section Example.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis J:x mod 128=111.
Theorem jal_writeback :
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. exact (PipelineFlow.jal_priority _ _ _ _ L E N C J). Qed.
Theorem jal_checker :
 FrontTranslation.memory env s j -> CsrPathExact.required env s j i ->
 PhysicalChecker.checked st.
Proof.
 intros M R. apply (CheckerOnly.check _ _ _ _ L).
 intros q Eq Warm. injection Eq as Eq. subst q.
 intros Ev Progress. right. right. right. right. left.
 refine (conj _ (conj M R)). apply PipelineFlow.jal;assumption.
Qed.
End Example.
```

### 发射和写回的共用证明

[整数 IQ 行来源](HumaDutStqFastTypeQBWakeCsrResident.v) 和 [pending 证明](HumaDutStqFastTypeQBWakeCsrEmpty.v) 同样适用于仍在等待发射的行。在非原子请求范围、正时刻和供电条件下，ROB 计数为零时可以推出 64 行都无效。结合最低空闲槽选择，[CsrFirst.first](HumaDutStqFastTypeQBWakeCsrFirst.v) 把实际 CSR 发射定位到第 0 行。对延后发射且该行未就绪的情形，端口 24 的优先级仍需检查前一拍的乘法，或前两拍的乘法与前一拍的 ALU 冲突。

[PipelineSymmetry.issued](HumaDutPipelineSymmetry.v) 串联唤醒、旁路选择和执行输入，覆盖 6 路整数发射。普通 ALU 和乘除法分别给出发射至完成的时序关系。调用 `PipelineIntegerReport.distinct_sources` 时，对于 OP 的两源，第二源只在版本拍或物理标签不同的情况下需要另给证据。相同寄存器号由 `PipelineSymmetry.same` 推出相同版本。两个物理读口的接线仍分别验证。[LsuStable.bypass](HumaDutNpcDeepLdIqLsuStable.v) 已从同版本的较早写回推出快速旁路未命中。整数写回及已经实际清除 pending 的加载无需另给重复值一致性证明。尚未完成的投机加载仍需处理同一 ROB 项重新分配前的重复写回。

[PipelineBypass.physical](HumaDutPipelineBypass.v) 检查 8 路各两个实际读口。选中通道命中时，该值被正确读出的充要条件是所有命中通道都没有为它增加新的置位。[PipelineBranchRoute.alias](HumaDutPipelineBranchRoute.v) 对两源版本相同的条件分支，分别证明执行和参考比较器的两个输入相等，因而无需知道实际数值。该路径可通过 `PipelineNormal.request` 中的 `identical` 分支进入。

[PipelineIqRead.issued](HumaDutPipelineIqRead.v) 把双源读取与发射到完成的时序分开。普通 OP 和乘除法复用同一套标签版本、物理值与旁路证明，传入各自的发射历史。[BusyWindow.wake](HumaDutNpcDeepLdIqBusyWindow.v) 对有效非零物理源检查当拍实际进入队列的请求，排除类型 18，并检查旁路仲裁与广播。仲裁也可以由锁定和命中端口证据推出。


[PipelineResult.run](HumaDutPipelineResult.v) 用结果谓词描述各执行单元的差异。给定分配代次、普通执行类型、非零物理标签和完成拍证据，它把写回许可、目标标签和执行结果联系到最后一次写回。各执行单元仍需分别证明同一 ROB 项完成时产生该结果。

| 路径 | 各自证明的执行条件 |
| --- | --- |
| [整数运算](HumaDutPipelineImmediateReplay.v) 和 [JAL、JALR](HumaDutPipelineLinkReturn.v) | 共用 [发射与停顿](HumaDutPipelineImmediateStall.v) 和 [执行选择](HumaDutPipelineImmediateDrive.v)。跳转单独证明 PC 和常数 4 的来源，且只有加法能选择 PC |
| [乘法](HumaDutPipelineProductReplay.v) | 由两拍乘法流水和修复选择推出高位或低位乘积 |
| [除法与取余](HumaDutPipelineDivideReplay.v) | 按接收点、忙区间和结果记录追踪可变时延，包含除零和有符号溢出 |


[PipelineIssue.transfer](HumaDutPipelineIssue.v) 将写入、任意拍保持、选中读出串联起来。每种队列分别证明写端口归属、区间内没有覆盖、读端口取自同一行以及运行条件。这样允许两条路径有不同的行数和停顿长度。[分支读出](HumaDutPipelineBranchRead.v) 和整数发射共用这条定理。两者共用 [165 位包的源标签切片](HumaDutCsrPathIqOperandMap.v)，各自证明读使能。

[PipelineSourceValue.read](HumaDutPipelineSourceValue.v) 把六个整数口和两个分支口的物理源值与退休版本联系起来。[PipelineBranchRoute.next](HumaDutPipelineBranchRoute.v) 对条件分支检查两个源，对 JALR 只检查 rs1。只有非零有效物理标签才要求非原子请求范围延长一拍、旁路仲裁和快速响应条件。只读 x0 时可用第二个示例。两个示例均保留正常退休和编码条件。

```coq
Section BranchExample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis V:PipelineBranch.supported x.
Theorem branch_or_jalr_next :
 (forall k l, NpcDeepRecord.source s j old i (S k) l ->
  forall b:bool,(x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
  PipelineSourceValue.ready s j i k x b) ->
 PhysicalEvent.passes st 24.
Proof. exact (PipelineBranchRoute.next _ _ _ _ L E N C V). Qed.
Theorem zero_source_next :
 bitSlice x 15 20=0 -> (x mod 128=99 -> bitSlice x 20 25=0) ->
 PhysicalEvent.passes st 24.
Proof. exact (PipelineBranchRoute.zero_next _ _ _ _ L E N C V). Qed.
Theorem same_source_next :
 x mod 128=99 -> bitSlice x 15 20=bitSlice x 20 25 ->
 PhysicalEvent.passes st 24.
Proof.
 intros B A. exact (PipelineBranchRoute.same_priority _ _ _ _ L E N C V B A 24%nat ltac:(lia)).
Qed.
End BranchExample.
```

[PipelineBranchRoute.broadcast](HumaDutPipelineBranchRoute.v) 提供基于忙表的 #24 入口。对于实际使用的非零物理源，保留非原子范围和旁路压力条件。仅当存在仍待写回的生产者时，才要求发射拍有快速旁路，或忙位已清且满足广播响应条件。[PipelineWake.trace](HumaDutPipelineWake.v) 沿 128 位忙表回查至分派拍，区分当时已就绪和之后收到广播两种情况。忙位置位优先，因此旧广播不能跨过同标签的新分配。

分支、整数和 Store 都可以用 [WakeAnswer.request](HumaDutStqFastTypeQBWakeAnswer.v) 检查 18 路真实广播。其中 8–13 号端口在次拍允许输出时，可用 [WakeAlu.fast](HumaDutStqFastTypeQBWakeAlu.v) 处理非 CSR 广播，[WakeCsr.fast](HumaDutStqFastTypeQBWakeCsr.v) 处理共享端口的 CSR 广播。[WakeMul.fast](HumaDutStqFastTypeQBWakeMul.v) 处理 4、5 号乘法广播，要求广播拍和次拍信号 53563 均为低。其他情况仍需证明快速旁路，跨拍等待还要核对保持条件。

## 定理范围

[HumaJoint.v](HumaJoint.v) 的 `lane_assertions` 和 `trace_assertions` 处理模块化 checker 的 71 个断言。复位或无效槽可由生成语义直接排除。报告槽需满足 `LaneContract`。该记录包含读操作数、提交历史、写回、访存、后继 PC、CSR、取指、翻译和屏障义务。[HumaRefSettled.v](HumaRefSettled.v) 从同一个生成样本证明参考子模块组合赋值稳定性。[HumaRefEndpoints.v](HumaRefEndpoints.v) 将其用于 PC、IRQ 和 load。[HumaRefAllLinks.v](HumaRefAllLinks.v) 从生成样本证明 checker 和 RiscvTrans 的 383 个端口逐一对应。这个结果只涉及父子模块。

| 从零开始的编号 | 观察内容 | 主要依据 |
| --- | --- | --- |
| 62–70 | 两源寄存器、写使能、地址、数据和后态 | [RAT 与 PRF](HumaGpr.md)、[源译码](HumaReadDecode.v)、[写回](HumaGprEndpoint.v)、[参考寄存器后态](HumaWbBank.v) |
| 18、21–23 | store 使能、地址、位宽及掩码内数据 | [历史](HumaStore.v)、[掩码](HumaStoreChecker.v)、[参考写口](HumaStoreReference.v) |
| 25–61 | 异常、中断、特权级及 CSR 后态 | [事件与差异](HumaCsr.md)、[寄存器组](HumaCsrBank.v) |
| 24 | nextPC | [DUT 路径](HumaPc.v)、[参考选择器](HumaPcReference.v) |
| 17、19、20 | load 使能、地址、位宽 | [读口](HumaLoadChecker.v)、[读数据候选值](HumaLoadReference.v) |
| 0–11 | 取指、页表访问及物理地址 | [取指](HumaFetchChecker.v)、[翻译历史](HumaWalk.md)、[PTW](../verification/ptw/README.md) |
| 12–16 | FENCE、FENCE.I、SFENCE.VMA | [屏障](HumaFence.md) |

RV32M 的 [乘法](HumaMul.md) 与 [除法](HumaDiv.md) 有独立单元证明。RV32I 的组合算术可复跑 `python3.11 scripts/huma_alu_sat.py`。[整数退休入口](HumaDutPipelineIntegerReport.v) 将乘除法单元结果接入发射、冲刷、写回和 ROB 退休证明，仍要求下文列出的源操作数条件。

## FIFO 和流水线的共用证明

时间 `j` 表示时钟边沿前的状态，`S j` 表示更新后的状态。容量结论从首次复位边沿之后成立，未写过的存储单元仍保留未知初值。

| 结构 | 共用结论 | 实例 |
| --- | --- | --- |
| 环形队列 | [FifoHistory.maintained](HumaDutFifoHistory.v) 证明写指针等于读指针加占用量模深度，每个在队位置都有写入来源。允许清空后写入、同拍进出和空队列直通 | [8 项前后端 FIFO](HumaDutFrontOccupied.v)、[16 项指令 FIFO](HumaDutIqOccupied.v)、[16 项 PTAB](HumaDutPtabFlow.v) |
| 流水线顺序 | [PipelineOrder.compose](HumaDutPipelineOrder.v) 把前后两段严格保序的来源关系合并，`once` 排除同一来源重复消费 | [FrontOrder](HumaDutFrontOrder.v) 组合 [FIFO 来源顺序](HumaDutFifoOrder.v) 和两级预测延迟 |
| 前端停顿 | [FrontStage.locate、project](HumaDutFrontStage.v) 由分配记录找到最后一次接收，确定复位和保持区间。实例只需证明接收时的值和停顿时的保持 | [槽 PC](HumaDutNpcDeepJalFifoLane.v)、[预测方向和目标](HumaDutNpcDeepJalFifoTrace.v)、[指令字](HumaDutNpcDeepJalIqCode.v)、[槽有效位](HumaDutNpcDeepJalIqFirst.v) |
| 译码和重命名 | [Pipeline.stage](HumaDutPipeline.v) 和 [PipelineDut](HumaDutPipelineDut.v) 统一处理复位、采样与保持。译码使用下一拍寄存器值，重命名使用当拍输入总线 | [整数运算](HumaDutGprOpTrace.v)、[CSR](HumaDutCsrPathDecoded.v)、[分支](HumaDutNpcDeepBundle.v)、[Store](HumaDutStqFastTypeReplay.v) |
| 两级字段传递 | [PipelineTransport.send](HumaDutPipelineTransport.v) 只需给出原始字段与指令的关系、复位值、两级寄存器方程和分派选择方程。字段可以是元组 | [CSR 类型](HumaDutCsrPathClassFlow.v)、[写许可](HumaDutGprPermit.v)、[GPR 四字段](HumaDutGprPositiveReplay.v) 和 [原子操作标志](HumaDutStqFastTypeAmoDecode.v) |
| 故障与指令字段 | [PipelineFault.sent](HumaDutPipelineFault.v) 让队列中的故障位和任意指令字段同时传递。实例只需验证对应字段的选择与寄存器方程 | [运算选择](HumaDutGprOpTrace.v)、[Store 位宽](HumaDutStqFastTypeQBWidthSent.v)、[ROB 类型](HumaDutPipelineKind.v) |
| ROB 类型 | [PipelineKind.selected](HumaDutPipelineKind.v) 把操作码、类型和故障位的关系传到退休槽 | [访存分类](HumaDutStqFastTypeReplay.v) 和 [分支分类](HumaDutPipelineClass.v) |
| 流水线字段 | [PipelineField.decode、rename](HumaDutPipelineField.v) 统一证明总线切片、复位、采样和停顿。各实例提供字段宽度、偏移、新旧输入及寄存器接线证明 | [组末标志](HumaDutPipelineLastFlow.v)、[CSR 字段](HumaDutCsrPathFlow.v)、[Store 的 rs2 编号和浮点选择](HumaDutStqFastTypeQBDFlow.v) |
| 两级采样历史 | [PipelineOrigin.exact_source](HumaDutPipelineOrigin.v) 双向刻画最后一次采样与保持区间。[PipelineTimes.dispatch](HumaDutPipelineTimes.v) 组合两个区间，给出真实译码、重命名拍和全区间未复位 | [PipelineRetired.source、active](HumaDutPipelineRetired.v) 从 ROB 退休记录推出实际获选分派通道及每级采样时序 |
| 分派到 ROB | [PipelineRob.row](HumaDutPipelineRob.v) 将八路分派上成立的性质传至任意 ROB 行，分别检查初始空行、复位、未替换与实际获选通道 | [GPR 写许可](HumaDutGprPermit.v)、[CSR 目的字段](HumaDutCsrPathMarkReplay.v)、[移动消除](HumaDutMoveFacts.v) |
| 恢复时的顺序 | [PipelineOrderRob.before](HumaDutPipelineOrderRob.v) 证明跨过恢复拍仍存活的 ROB 代次，在重命名拍和通道组成的顺序中不晚于恢复分支 | 同一行用代次唯一性，不同行比较相对 ROB 头指针的距离，再将分派顺序传回重命名级 |
| 发射队列 | [IssueHistory.latest、retained](HumaDutIssueHistory.v) 反推最近写入和未覆盖区间。[Pipeline.stable](HumaDutPipeline.v) 证明区间内所观察字段不变 | [32 项分支](HumaDutNpcDeepBackHistory.v)、[64 项整数](HumaDutCsrPathRowHistory.v)。分支的[不可重复发射](HumaDutNpcDeepEpochOnce.v) 还使用 BRU 的真实清除条件 |
| 队列行更新 | [PipelineCell.step](HumaDutPipelineCell.v) 双向证明下一拍有效的条件。复位已解除、全局冲刷无效、本行允许，且发生写入或当前有效并保持。没有写入时，[retained](HumaDutPipelineCell.v) 一次推出原有效位、保持位和允许位 | [分支发射](HumaDutNpcDeepEpochOnce.v)、[访存发射](HumaDutNpcDeepLdIqStay.v)、[Store 数据](HumaDutStqFastTypeQBDOnce.v) 和 [Store 地址](HumaDutStqFastTypeQBSingleOnce.v) |
| 发射队列有效位 | [PipelineOccupancy.latest](HumaDutPipelineOccupancy.v) 从有效位门级更新式反推最近写入，证明区间内有电、全局冲刷信号 89879 为假且 running 为真 | [整数队列](HumaDutCsrPathRowHistory.v) 和 [分支队列](HumaDutNpcDeepBackHistory.v) 的 `retained` |
| 发射队列数据 | [PipelineIssue.transfer](HumaDutPipelineIssue.v) 从写端口、行使能和读端口推导选中包的字段关系。允许任意等待长度，要求同一行没有中间写入 | [整数队列](HumaDutGprIqHistory.v) 有 64 行、7 写 6 读，[分支队列](HumaDutNpcDeepIqHistory.v) 有 32 行、5 写 2 读。[访存队列](HumaDutNpcDeepLdIqHistory.v) 有 64 行、6 写 4 读。各自证明端口接线、独占选择和字段关系 |
| 六路整数执行端口 | [HeldStage.launch](HumaDutStqFastTypeQBHeldStage.v) 由寄存器更新反查发射拍，保留等待区间、ROB 号和物理目的标签 | [ALU](HumaDutStqFastTypeQBHeldLaunch.v)、[长延迟单元](HumaDutStqFastTypeQBHeldLong.v) 和 [CSR](HumaDutStqFastTypeQBHeldCsr.v) 经 [HeldAll.origin](HumaDutStqFastTypeQBHeldAll.v) 合流 |
| ROB 代次 | [PipelineAge.issued](HumaDutPipelineAge.v) 把分支发射的 [窗口上界](HumaDutNpcDeepLifeShort.v) 和 [环形分配计数](HumaDutNpcDeepLifeBudget.v) 复用到整数 IQ | [发射](HumaDutPipelineInteger.v)、[写回](HumaDutPipelineCompletion.v) 和 [访存互斥](HumaDutPipelineFlow.v) |
| 发射到返回 | [PipelineSlotTrace.trace](HumaDutPipelineSlotTrace.v) 从占用状态恢复最近一次有效接收及保持期间的字段关系 | [六路 ALU](HumaDutStqFastTypeQBHeldStage.v) 与 [CSR 串行槽](HumaDutCsrPathSerialLive.v) |
| 物理寄存器最后写回 | [PipelineLastHit.same](HumaDutPipelineLastHit.v) 用物理标签唯一性和 pending 清除后的保持性质证明命中的是同一 ROB 项，且最后一次整数写回发生在清除拍 | [允许停顿的寄存器运算](HumaDutNpcDeepLdIqReplay.v) 与 [普通写回](HumaDutPipelineWriteback.v) |
| 内存写回归属 | [IqLoadMatch.memory](HumaDutCsrPathIqLoadMatch.v) 从合法轨迹和非原子请求范围证明内存响应对应在窗、未完成且物理标签一致的 ROB 项 | [整数路径排除 LSU 干扰](HumaDutPipelineLsu.v)、[Store 数据来源](HumaDutStqFastTypeQBHeldSeedOnce.v) 与 [CSR](HumaDutCsrPathIqPairControl.v) |
| 执行流水线 | [PipelineExec](HumaDutPipelineExec.v) 复用使能选包、恢复字段替换后的复位选择和寄存器采样，各实例单独核对字段偏移 | [Store 地址与宽度](HumaDutStqStaFields.v)、[Store 数据](HumaDutStqDataReg.v)、[原子操作标志](HumaDutStqFastTypeScReg.v) |

[PipelineClass.control](HumaDutPipelineClass.v) 将同一条指令的类型和故障位配对，经译码、重命名、分派、ROB 保持与退休槽选择，得到实际分支类型。在无陷阱路径，条件分支对应 4，JALR 对应 2，JAL 对应 1。传递时必须区分译码寄存器的下一拍与重命名的本拍输入。将两者都读成下一拍会在停顿边界错配。

指针关系本身不能排除溢出。[FrontFlow](HumaDutFrontFlow.v) 证明前后端 FIFO 至多 8 项，指令 FIFO 出队时只能在旁路和写入前后端 FIFO 中二选一。[PtabFlow.synchronized](HumaDutPtabFlow.v) 证明 PTAB 与指令 FIFO 同拍消费。PTAB 为空时可以取本拍写入。

[PipelineTap.sampled](HumaDutPipelineTap.v) 从两个 301 位的 BPU 寄存器包中提取第 300 位。[PtabBound.maintained](HumaDutPtabBound.v) 与 [FrontBalance.maintained](HumaDutFrontBalance.v) 联合证明

```text
取址 FIFO 项数 + I-cache 请求有效位 + 指令 FIFO 项数
    ≤ PTAB 项数 + BPU 第 0 级有效位 + BPU 第 1 级有效位
    ≤ 15
```

[NpcDeepJalFaBalance.equal](HumaDutNpcDeepJalFaBalance.v) 进一步证明复位之后、当前拍 PTAB 未清空时，第一个不等式取等号。[CacheFlush](HumaDutCacheFlush.v) 把预译码冲刷对应到下一拍清空，把 FENCE.I 对应到当拍清空。[单槽流水线](HumaDutPipelineSlot.v) 允许请求直通、等待和同拍收发。[缓存守恒](HumaDutNpcDeepJalFaExact.v) 还证明在复位释放且未取消请求时，本拍响应数加下一拍等待数等于本拍新请求数加原等待数。这里没有假定内存会在有限时间内响应。

[RankAligned.same](HumaDutRankAligned.v) 证明同一次发送的两条路径追溯到同一拍取址写入。取址 FIFO 允许撤销队尾，指令 FIFO 和 PTAB 允许清空，PTAB 还允许空队列直通。各自的 RTL 连接分别核对。

1. [FifoLive.delivered](HumaDutFifoLive.v) 证明连续运行且未清空的区间内，较新记录已出队时，较早入队的记录已经出队。[FetchMatch.bound](HumaDutFetchMatch.v) 结合两拍预测延迟，排除预测来源晚于取址来源。
2. [FifoRank.prior](HumaDutFifoRank.v) 以累计出队数反推旧位置。[RankBalance.interval](HumaDutRankBalance.v) 把 I-cache 等待槽纳入计数，覆盖直通和跨拍返回。
3. 对于取址写入拍 `t` 和前端发送拍 `a`，[RankAligned.rank](HumaDutRankAligned.v) 证明从 `t+2` 到 `a` 之前的 IQ 出队数恰等于 `t+2` 的 PTAB 原占用量。若当前仍在取更早的预测记录，[RankFlow.limit](HumaDutRankFlow.v) 会推出出队数严格较小，从而矛盾。

证明用到[取址队列撤销与出队的约束](HumaDutFaSafe.v)和[请求槽的保持、返回与清空](HumaDutCacheCount.v)。因此即使 RTL 省略指令 FIFO 写口的满检测，也能推出不会满队列写入。

[FrontWindow.covers](HumaDutFrontWindow.v) 跟踪 FTQ 尾指针之前连续写过的行数。尾指针回退时，保留窗口中仍能覆盖的部分。窗口达到 64 项后，所有行都有过写入，即使以后复位也保留这一历史事实。该结论只说明有写入来源，判断是否属于当前指令还需要比较字段和有效位。原来的 [连续写满 64 项](HumaDutFrontSweep.v) 可由 `FrontWindow.swept` 接入。

[FrontPacket.origin](HumaDutFrontPacket.v) 对任意有写入记录的 FTQ 行给出最近写入拍、前端发送拍、指令 FIFO 和 PTAB 的来源拍。[FrontOrder.same_packet](HumaDutFrontOrder.v) 证明在同一合法轨迹上，如果两个 FTQ 查询共享指令 FIFO 或 PTAB 中任一侧的写入拍，它们的前端发送拍和另一侧写入拍都相同。不同取指请求可以重复同一个 PC，因此只用来源拍识别请求。

* [FrontWalk.reached](HumaDutFrontWalk.v) 从退休槽反推最近一次取指查询和五个取指字段。[FrontRetirePc.address](HumaDutFrontRetirePc.v) 从八个退休读口和 FTQ 最近写入推出取指 PC 加上槽偏移等于退休 PC。[FrontContext.lookup](HumaDutFrontContext.v) 证明取指查询拍至前端发送拍的 satp 和特权级一致，尚未延伸至退休拍。[FrontLane.packet](HumaDutFrontLane.v) 将 617 位实际队列与 447 位检查器队列的指令和有效位联系起来。非 0x13 的指令可推出源槽有效。0x13 也可能来自无效槽填充，因此要求源槽有效或对应 FTQ 写入时的槽有效。接入 [Refinement.translation](HumaDutRefinement.v) 时还需数据侧记录和地址翻译或旁路条件。PTAB 的结论覆盖写入时序和指针，尚未覆盖所有预测字段的值。
* [FrontJal.decode](HumaDutFrontJal.v) 从发射的 JAL 反查预译码拍。[首个 taken 的优先选择](HumaDutNpcDeepJalPdFirst.v)、[八路目标选择](HumaDutNpcDeepJalPdVote.v) 和 [1151 位 FIFO 的传递](HumaDutNpcDeepJalFifoControl.v) 将预译码结论传到 FTQ。[指令 FIFO 路径](HumaDutNpcDeepJalIqControl.v) 进一步从 16 行、每行 617 位的数据和 [J 型偏移](HumaDutNpcDeepJalIqOffset.v) 推导类型和目标。无效或页错槽输入固定为 19，故 JAL 操作码可排除这两种情况。[首个有效 taken](HumaDutNpcDeepJalIqFirst.v) 已归结到分配槽有效。[IbUnique.allocation](HumaDutNpcDeepJalIbUnique.v) 证明 64 个缓冲行和 8 个旁路端口各自至多命中一个槽。[缓冲历史](HumaDutNpcDeepJalIbAgeOrigin.v) 由实际分派证明对应写入存在，空缓冲旁路允许同拍来源。[恢复后的距离](HumaDutNpcDeepJalIbAgeRestart.v) 在误预测时按恢复编号重定位，累计距离加本拍分配不超过 64 时直接排除同编号覆盖。超过 64 时，[AgeBound.protect](HumaDutNpcDeepJalIbAgeBound.v) 将条件化为两项计数约束，见下文。[两侧取指路径](HumaDutNpcDeepJalFaMatch.v) 分别追溯到 I-cache 取址和 PTAB 写入前两拍的预测请求。[RankAligned.pc](HumaDutRankAligned.v) 已由电路证明两侧 PC 相同，JAL 接口不再要求地址对齐证据。

### 从退休反查指令

[RobSlice.capture](HumaDutRobSlice.v) 统一证明 ROB 内任意已核对接线的字段如何复位、写入和保持。[RobTagCert](HumaDutRobTagCert.v) 检查全部 128 行的两个字段，[RobTagTrace.tags](HumaDutRobTagTrace.v) 在读出编号等于物理行号时，证明退休读口的 FTQ 编号和槽号分别等于译码包里相应字段。六位编号取自退休行的 84 至 79 位，三位槽号取自 78 至 76 位。

[FrontRetired.active](HumaDutFrontRetired.v) 从实际退休事件和共享发射历史取得完整路径。它允许指令字、FTQ 行号、槽号同时为零。有效性来自以下两条控制路径。

1. [PipelineActive.replay](HumaDutPipelineActive.v) 把 ROB 行当作可停顿的流水级，用译码和重命名已使用的 [PipelineOrigin.exact_source](HumaDutPipelineOrigin.v) 反查最近一次有效分配。行号来自存活的 ROB 行，分派端口由该次写入决定。
2. [PipelineValid.selected](HumaDutPipelineValid.v) 在指令缓冲区存储路径上复用同一定理，取出最近一次写使能。旁路路径直接按有效输入的顺序确定通道。两条路径都核对多路选择器的控制位，并用单选性排除多个输入。

[PipelineWidth.instruction、sources](HumaDutPipelineWidth.v) 因而在合法轨迹和 `StqFastTypeQNoA.rv32im` 下证明 #62–66。无需指令非零、算术编码、翻译成功或数据生产者前提。此结论只涉及检查器的源寄存器断言，不覆盖取指地址翻译本身。下列较早的入口仍可在已有局部证据时使用。

[FrontRetired.physical](HumaDutFrontRetired.v) 要求退休拍大于零、槽号小于 8、ROB 来源指令非零，且从译码后一拍到退休前一拍没有新写入覆盖该 FTQ 行。满足这些条件即可推出指令一致、FTQ 有写入记录和对应槽有效，包括指令值为 0x13 的情形。对合法分派，缓冲写入至译码当拍的保护已经由 [AgeCover.through_decode](HumaDutNpcDeepJalIbAgeCover.v) 证明。

[FrontRetired.event](HumaDutFrontRetired.v) 提供另一种证明这段保护的方法。实际退休事件、非零来源指令和共用的 [SharedIssue.recovery](HumaDutSharedIssue.v) 给出 ROB 来源。[PipelineRetired.held_source、quiet](HumaDutPipelineRetired.v) 将该行最近一次分配与译码记录对应，推出到退休前未复位、未冲刷。这样只需对可能绕回的拍检查 [AgeBound.stable](HumaDutNpcDeepJalIbAgeBound.v) 的两项计数约束。

1. 从源组分配拍到所考察拍之前，普通出队数没有超过分配时已有的旧组数。
2. 分派后每次误预测恢复都保留源组，即从源组起的累计分配数减去恢复丢弃数仍大于零。

[AgeLedger.valid](HumaDutNpcDeepJalIbAgeLedger.v) 同时跟踪这两类组的数量、真实 FTQ 计数和尾指针。[AgeLast.release](HumaDutNpcDeepJalIbAgeLast.v) 以真实退休有效位和对应 ROB 行的第 75 位确定组末出队。[AgeGuard.older_from_rob](HumaDutNpcDeepJalIbAgeGuard.v) 为第一项提供另一条证明。分派入 ROB 后只比较一次，要求该指令前的 ROB 组末数不超过对应 FTQ 旧组数。再由 [AgeShift.shift](HumaDutNpcDeepJalIbAgeShift.v) 将这个界传递到需要检查的拍，包含误预测恢复时第 75 位被重新置位的情况。

退休侧通过 [PipelineRetired.generation](HumaDutPipelineRetired.v) 锁定 ROB 分配代次，由 [PipelineResident.held](HumaDutPipelineResident.v) 从连续存活推出逐拍保持，[AgeGeneration.origin](HumaDutNpcDeepJalIbAgeGeneration.v) 因而只需要一次比较和第二项恢复条件。JAL 在发射拍结束检查，使用一次比较时仍需确认至发射拍的保持条件。退休路径的两项计数约束可以由下述共享历史推出。

[FrontRetired.issue_word](HumaDutFrontRetired.v) 在上述退休事件、非零来源指令、恢复和计数条件下，直接给出 ROB 来源指令字等于检查器取指字，不额外要求译码使能。

[AgeStock.stable](HumaDutNpcDeepJalIbAgeStock.v) 允许用[组末数量上界](HumaDutNpcDeepJalIbAgeSupply.v)替代第一项。源组分配时 ROB 已有的组末数，加上此后到目标分派通道之前新增的组末数，不得超过源组分配时的 FTQ 计数。[RecCount.positive](HumaDutNpcDeepJalRecCount.v) 对存活的源组证明恢复后计数仍为正，给出第二项。

[FrontRetired.recovered](HumaDutFrontRetired.v) 从合法轨迹和 `SharedIssue.history` 推出退休窗口保护。它把下列三个证明连起来。

1. [PipelineReplay.both](HumaDutPipelineReplay.v) 对任意类型的字段组合译码、重命名两级的使能、复位与停顿。[PipelineSampling.pipeline](HumaDutPipelineSampling.v) 对任意级数证明采样顺序不反转。停顿允许两次看到同一来源，严格顺序还要证明消费条件。[Store 分派顺序](HumaDutStqFastTypeQBChronology.v) 使用了这个区分。
2. [PipelineLast.appended](HumaDutPipelineLast.v) 从 ROB 新写入的第 75 位反推指令缓冲区内的组末位置。它核对 [ROB 写入通道](HumaDutPipelineLastMux.v)、[两级采样](HumaDutPipelineLastRob.v)、[64 个存储行和 8 条旁路](HumaDutPipelineLastIb.v)，再从[更高通道均无效](HumaDutPipelineLastRank.v)推出该位置是最后一个有效输入。这里仅讨论新写入，恢复分支另行置位由恢复证明处理。
3. [RecAll.maintained、stable](HumaDutNpcDeepJalRecAll.v) 联合跟踪复位、冲刷、恢复和普通出入队。结合 [FrontRetired.ends](HumaDutFrontRetired.v) 给出的组末位置，可推出第一项所需的组末数量上界。

[CheckerOnly.pipeline](HumaDutCheckerOnly.v) 把普通算术和 Store 的操作条件都写在 ROB 来源指令上。`aligned` 用同一条发射历史和同一个 FTQ 窗口推出指令匹配，供取指翻译及两类操作使用。CSR、翻译数据、异常控制以及各自的操作数来源仍有条件。

这份证明同时用于 [普通算术](HumaDutCheckerOnly.v)、[Store](HumaDutStoreDecoded.v) 和 [取指翻译](HumaDutFrontTranslation.v)。翻译仍需旁路成立或页表数据与标签等条件。JAL 发射前的保护区间与退休前的区间终点不同，不能直接把前者的未覆盖结论延长到退休。

[SharedIssue.derive](HumaDutSharedIssue.v) 让 GPR、Store 和 nextPC 共用 ROB 重定向与发射历史。[StqFastTypeQBPipeControl.reduce](HumaDutStqFastTypeQBPipeControl.v) 从合法轨迹、无原子请求和 JAL 取指条件推出 STQ 提交时旧标签已清除。证明分三步。

1. [译码反推](HumaDutStqFastTypeQBPipeType.v) 和 [两级停顿与分派顺序](HumaDutStqFastTypeQBPipeOrder.v) 证明较老的标签分配者已在 Store 分派时或之前进入 ROB，并且是分支。
2. [检查点回读](HumaDutStqFastTypeQBRestoreControl.v) 解释分支恢复时哪些标签得以保留。
3. [分支执行与 STQ 标签清除](HumaDutStqFastTypeQBPaidControl.v) 从真实 BRU 反馈和 STQ 写入历史推出所需的提交条件。

[FrontRetired.history、pending](HumaDutFrontRetired.v) 提供另一条路径。对真实恢复分支，[RecDirect](HumaDutNpcDeepJalRecDirect.v) 利用连续存活的 ROB 代次反查源组和预译码结果，排除 JAL 触发该恢复。[RecClean](HumaDutNpcDeepJalRecClean.v) 逐拍归纳，只用较短前缀上已证的分支标签清除条件。这样从合法轨迹和非原子请求就能推出 `pending`。上层用 [rv32im](HumaDutStqFastTypeQNoA.v) 限定实际分派的 STQ 请求不含操作码 0x2f，即可推出共享发射历史。调用方无需对所有已发射的 JAL 提供取指正确性。

[RecNext.paths](HumaDutNpcDeepJalRecNext.v) 为 nextPC 提供普通控制流入口。[RecOperands.linked](HumaDutNpcDeepJalRecOperands.v) 从退休指令和发射来源推出 FTQ 行保持。仍要检查分支来源隔离、译码有效性和操作数。条件分支要求比较结果一致，并在相关情形检查顺序后继。JALR 要求基址一致。

[PartLoad.reduce](HumaDutNpcDeepPartLoad.v) 单独处理来源隔离。对 128 个 ROB 行，它排除了共享整数执行通道的诊断写入。还需证明在同一代次的相关时间区间内，加载通道不会同时认领该行。

[PartGeneration.reduce](HumaDutNpcDeepPartGeneration.v) 用另一种方式处理同一隔离条件。它排除 SC，剩余条件要求同编号的加载请求属于最近一次 ROB 分配之后的代次。

[PipelineLoad.isolation](HumaDutPipelineLoad.v) 在非原子请求范围和实际控制流退休事件下，同时推出上述部分隔离和加载端口归属。[LdWindow](HumaDutNpcDeepLdWindow.v) 将 64 行加载队列各自视作带使能的流水级，使用 `PipelineOrigin.exact_source` 找到每个有效行所属的最近分配。此处的 [local](HumaDutNpcDeepLdControl.v) 仍要求被选择的行有效、未分配的存活行来自上一拍、冲刷后行已清空，并且未重分配的存活行仍有对应的 ROB 所有者。

### 整数运算的控制和结果

[PipelineArithmetic.controls](HumaDutPipelineArithmetic.v) 对实际退休事件，在非原子请求范围、无冲刷、仲裁条件、取指翻译条件、取指无故障和合法整数运算编码下，联合证明 #17–24 及 #62–68。包含 nextPC、目的寄存器写使能和地址。这条路径无需 CSR 更新证据或执行结果数据。若只需 #62–66，使用上面的 `PipelineWidth.sources`，条件更少。

[PipelineArithmetic.delivered](HumaDutPipelineArithmetic.v) 和 [PipelineLink.supplied](HumaDutPipelineLink.v) 共用 [PipelineDelivery.reduce](HumaDutPipelineDelivery.v)。在 RV32IM 请求范围内，从退休行回溯到分配，推导同一代 ROB 项在完成时没有复位或全局冲刷。[ordinary 和 allocated](HumaDutPipelineArithmetic.v) 用分派包类型、移动消除位和空闲表游标证明实际发往整数队列的指令获得非零物理目的号。移动消除的 ADDI 仍走 [MoveRoute](HumaDutMoveRoute.v)，乘法与除法保留各自的数据证明。

[PipelineWriteback.reduce](HumaDutPipelineWriteback.v) 的 `packet` 入口覆盖普通 ADDI、立即数运算和跳转的链接寄存器写回。清 pending 时仍需写许可、重定向掩码和执行数据。由 [实际发射](HumaDutGprIqFire.v) 和 [LDQ 互斥](HumaDutNpcDeepLdIqReturn.v) 确认整数完成，再由 [写回端口的来源](HumaDutPipelineRecovery.v) 还原该 ROB 行的物理标签。如果最后一次写回更晚，[PipelineLsu.resolve](HumaDutPipelineLsu.v) 会排除 LSU 干扰。[PipelineLastHit.same](HumaDutPipelineLastHit.v) 利用物理号唯一性推出相同的 ROB 号和写回拍。[HeldWaiting.result](HumaDutStqFastTypeQBHeldWaiting.v) 表明写回需要 pending 第 0 位仍为 1，与清除后未重分配的状态矛盾。

[PipelineLsu.resolve](HumaDutPipelineLsu.v) 把最后写回的 LSU 条件与 Store、CSR 的证明联系起来。[IqLoadRead.trace](HumaDutCsrPathIqLoadRead.v) 从内存响应追溯到 LDQ 读口，[AgAge.origin](HumaDutNpcDeepLdIqAgAge.v) 找到最近一次地址生成并证明 ROB 编号保持。[AgDest.same](HumaDutNpcDeepLdIqAgDest.v) 核对当时的目的物理号，[IqLoadMatch.tag](HumaDutCsrPathIqLoadMatch.v) 把它与响应时 ROB 中记录的物理号联系起来。[IqLoadResult.active](HumaDutCsrPathIqLoadResult.v) 证明该项在有效窗口内且有等待位，[IqIssuer.memory_at](HumaDutCsrPathIqIssuer.v) 据此推出该物理号受保护。与整数分配项的物理号相同就必须是同一个 ROB 项，而其分派类型排除了内存响应。这里使用非原子请求范围，[NoSc.excluded](HumaDutNpcDeepLdIqNoSc.v) 在此范围内排除 SC。

### 整数结果与写回

[PipelineIntegerReport](HumaDutPipelineIntegerReport.v) 从实际退休槽选择指令并推导通用译码条件。下表各入口共用合法轨迹、退休事件和 RV32IM 请求范围。`priority` 及 `checker` 还要求 `control`，包括无全局冲刷、允许的中断仲裁、前端翻译条件和该槽无取指页故障。优先断言涵盖 #17–24、#62–70。完整 checker 入口另需 `CsrPathExact.required`。

单独核对优先断言时，`priority_clear` 可以用 [OrdinaryEntry.clear](HumaDutOrdinaryEntry.v) 替代 `control`。这条路径直接要求无全局冲刷、中断仲裁条件和报告拍信号 99521 为零。它用 [退休指令的 FTQ 历史](HumaDutFrontRetired.v) 推出来源，不需要页表遍历证据。它不证明地址翻译正确。

对于 [GprPositiveLookup.encoding](HumaDutGprPositiveLookup.v) 覆盖的所有整数编码，包括 M 扩展，`controls` 可直接检查 #17–24 和 #62–68。rd=x0 时 `priority_clear` 还覆盖 #69–70。非零 rd 的执行数据仍按下表核对。

| 指令 | 非零 rd 所需的执行证据 |
| --- | --- |
| LUI、AUIPC、ADDI rs1=x0 | 使用 `independent`。无需提供发射 PC、旁路、写回数据或移动消除标志 |
| 一般 ADDI | [移动消除](HumaDutPipelineImmediateMove.v) 时已推出别名一致性。仅在未消除时需要 [实际第一源的就绪证明](HumaDutPipelineImmediateWake.v) |
| SLTI、SLTIU、XORI、ORI、ANDI、SLLI、SRLI、SRAI | [立即数执行](HumaDutPipelineImmediateLogic.v) 只读取 rs1，移位量取自指令。rs1=x0 时无需旁路条件 |
| ADD、SUB、AND、OR、XOR、SLT、SLTU、SLL、SRL、SRA | [寄存器路径](HumaDutNpcDeepLdIqBusyWindow.v) 需要非零源的当拍队列请求条件、仲裁和快速旁路或广播响应 |
| MUL、MULH、MULHSU、MULHU、DIV、DIVU、REM、REMU | [乘除法共用入口](HumaDutPipelineProductStall.v) 按实际发射时刻检查双源，并分别证明固定或可变延迟下的结果 |

[PipelineIntegerReport.base](HumaDutPipelineIntegerReport.v) 按操作码、funct3 和 funct7 穷举合法的 RV32IM 整数计算指令。入口 `sources` 对 OP-IMM、OP 分别检查实际使用的源，rs1 和 rs2 都是 x0 时自动消去旁路条件。OP 的 funct7=1 时由同一入口调用 [乘法](HumaDutPipelineProduct.v) 和 [除法及取余](HumaDutPipelineDivide.v) 的 readback_clear 入口。非零 rd 仍需在实际授权点满足 [双源条件](HumaDutPipelineProductRead.v)，有效物理源须满足当拍队列请求和旁路条件。

[发射 PC](HumaDutPipelineImmediatePc.v) 的证明将 FTQ 来源、实际分配、IQ 行和六路端口对应起来。[立即数执行](HumaDutPipelineImmediateDrive.v) 和 [停顿回放](HumaDutPipelineImmediateReplay.v) 把这些输入传递到写回。示例直接给出指令位条件，便于检查是否引入额外的执行假设。

```coq
Section IntegerExample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:PipelineIntegerReport.control env s j.
Hypothesis Op:x mod 128=23 \/ x mod 128=55 \/
 (x mod 128=19 /\ bitSlice x 12 15=0 /\ bitSlice x 15 20=0).
Lemma independent_request : PipelineIntegerReport.request s j i x.
Proof.
 left. destruct Op as [U|[U|[A [F Z]]]].
 - left;now left.
 - left;now right.
 - right. exact (conj (conj A F) Z).
Qed.
Theorem independent_priority :
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. exact (PipelineIntegerReport.priority _ _ _ _ L N E C independent_request). Qed.
Theorem independent_checker :
 CsrPathExact.required env s j i -> PhysicalChecker.checked st.
Proof. exact (PipelineIntegerReport.checker _ _ _ _ L N E C independent_request). Qed.
End IntegerExample.

Section ClearExample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:OrdinaryEntry.clear old st.
Theorem addi_priority :
 x mod 128=19 -> bitSlice x 12 15=0 ->
 (bitSlice x 7 12<>0 -> MoveRoute.marker s j i<>1 -> PipelineImmediateWake.inputs s j i x) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros I F D. refine (PipelineIntegerReport.priority_clear _ _ _ _ L N E _ C).
 right. left. exact (conj (conj I F) D).
Qed.
Theorem eliminated_move :
 x mod 128=19 -> bitSlice x 12 15=0 -> MoveRoute.marker s j i=1 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros I F M. apply (addi_priority I F). intros NZ No. contradiction.
Qed.
Theorem upper_priority :
 (x mod 128=23 \/ x mod 128=55) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros O. refine (PipelineIntegerReport.priority_clear _ _ _ _ L N E _ C).
 left. left. exact O.
Qed.
Theorem base_priority :
 GprPositiveLookup.encoding x -> PipelineIntegerReport.sources s j i x ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros K D. exact (PipelineIntegerReport.priority_clear _ _ _ _ L N E
    (PipelineIntegerReport.base _ _ _ _ K D) C).
Qed.
Theorem distinct_priority :
 GprPositiveLookup.encoding x -> PipelineIntegerReport.distinct_sources s j i x ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros K D. exact (base_priority K (PipelineIntegerReport.share _ _ _ _ D)).
Qed.
Theorem all_immediate_zero :
 x mod 128=19 -> GprPositiveLookup.encoding x -> bitSlice x 15 20=0 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros O K Z. apply (base_priority K). intros NZ. split;intros;try contradiction;lia.
Qed.
Theorem all_register_zero :
 x mod 128=51 -> GprPositiveLookup.encoding x ->
 bitSlice x 15 20=0 -> bitSlice x 20 25=0 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros O K X Y. apply (base_priority K). intros NZ. split;[intros;lia|].
 intros _ [P|P];contradiction.
Qed.
End ClearExample.
```

对 ADD、SUB、AND、OR、XOR，可按手中证据选择入口。

| 证据 | 可用入口 | 仍需核对 |
| --- | --- | --- |
| 发射紧邻写回 | [LdIqSupplied.reduce](HumaDutNpcDeepLdIqSupplied.v) | 对实际命中端口，写回拍 236994 为低，前一拍未保持，两个操作数一致。最后一次写回需排除 LSU 并核对 ROB 号 |
| 已掌握发射请求 | [PipelinePending.reduce](HumaDutPipelinePending.v) | 发射时序、标签和操作数，以及最后一次写回的 LSU 与 ROB 条件 |
| 已知旁路和仲裁状态 | [PipelineArithmetic.window](HumaDutPipelineArithmetic.v) | 非零 rd 且实际发射口的源标签非零时，非原子请求范围延伸到报告拍，并检查快速旁路及受阻保持条件 |
| 已知唤醒广播历史 | [PipelineArithmetic.broadcast](HumaDutPipelineArithmetic.v) | 同样保留非原子请求和仲裁条件，可用分配后到发射前的 [响应与保持](HumaDutNpcDeepLdIqWakeAccount.v) 替代发射拍的快速旁路条件 |
| 发射后可能停顿 | [LdIqReplay.reduce](HumaDutNpcDeepLdIqReplay.v) | 对六路中实际命中的端口，核对发射拍的两个操作数与报告拍信号 215200、215215。保持区间、重定向掩码、最后写回的 ROB 号与 LSU 互斥已推导 |
| 已掌握最后一次写回的执行数据 | [PipelineArithmetic.readback](HumaDutPipelineArithmetic.v) | 非零 rd 时提供 [GprLastTrace.data](HumaDutGprLastTrace.v)。这条入口不固定发射拍，已接入 [CheckerOnly.pipeline](HumaDutCheckerOnly.v) |

[PipelineAge.safe](HumaDutPipelineAge.v) 仍可用于直接证明代次。短区间检查少于 16 拍且回滚偏移加一等于 ROB 项数，长区间检查累计分配不会绕回目标位置。对实际 ALU 保持区间，[PipelineHold.interval](HumaDutPipelineHold.v) 从电路推出无全局冲刷。

[PipelineArithmetic.result](HumaDutPipelineArithmetic.v) 覆盖 #69–70。rd 为 x0 时不要求执行数据，其他情形可提供上述 `supply`、 [执行路径证据](HumaDutArithmeticRoute.v) 或 [写回值一致](HumaDutArithmetic.v)。

[PipelineRegisterReference.operands](HumaDutPipelineRegisterReference.v) 核对报告拍 215200、215215 的读口选择、寄存器号和读值。x0 读零，同拍较早槽的写入按程序序参与版本选择。[OperandAlu.issued](HumaDutCsrPathIqOperandAlu.v) 在发射侧核对两个源使能和七位物理号。[PipelineRegisterVersion.named](HumaDutPipelineRegisterVersion.v) 证明重命名采样和退休时的版本指向相同的物理号。该结论绑定同一条指令的 ROB 分配和实际 IQ 授权，不能仅凭 ROB 行号复用。

[PipelineRegisterWindow.reduce](HumaDutPipelineRegisterWindow.v) 对两个源分别处理零物理号和非零物理号。对后者，[LdIqFetch.read](HumaDutNpcDeepLdIqFetch.v) 用 Store 共用的写回唯一性、快速旁路和仲裁保持证明，把发射拍的读值还原到版本所指拍。版本拍可以是退休拍或前一拍。此路径已接入 `CheckerOnly.pipeline` 的 `final_data` 分支。它不要求提供操作数相等、独立的寄存器标签匹配或旁路数据等式。

[PipelineOperandWindow.issued](HumaDutPipelineOperandWindow.v) 也复用源值证明。在实际分配、授权和时序条件下，OP-IMM 的第一个寄存器输入与报告拍读口一致，第二个为零，LUI 和 AUIPC 的两个寄存器输入都为零。OP-IMM 还需要延长一拍的非原子请求条件和读口就绪条件。立即数与 PC 另走其他通路，这里只核对寄存器输入。

下列六个定理都要求合法轨迹、实际退休事件、RV32IM 请求范围及 `regular` 中的无冲刷、仲裁、取指和编码条件。前三个定理只在 rd 非零时要求执行数据，依次展示紧邻写回、允许停顿和只检查端口控制的入口。第四个定理接受唤醒广播历史。`register_all` 增加 CSR 条件后核对全部 71 项断言。`zero_sources` 允许任意 rd，要求两个源寄存器号均为零，只核对 #17–24 和 #62–70。此时无需快速旁路、仲裁保持或延长一拍的非原子请求条件。

```coq
Section RegisterExample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) (fst(s j)) i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:PipelineArithmetic.regular env s j.
Theorem register_writeback c :
 ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 -> NpcDeepLdIqSupplied.supplied s j i) ->
 forall n,(69<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros Enc D n B.
 refine (PipelineArithmetic.result _ _ _ _ L N E C _ n B).
 intro NZ. right. left.
 unfold PipelineArithmetic.supply. intro _rd.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W.
 pose proof (PipelineArithmetic.selected env s j c Enc) as R.
 rewrite <-W, R.
 left. right. right. exact (D NZ).
Qed.
Theorem register_with_stall c :
 ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 ->
   let row:=RobPhysical.index (fst(s j)) i in
   forall t m, WbRobNonzero.allocated_lane s j row t m ->
   forall p, (S(S t)<=p<j)%nat -> WbRobTransition.clears s p row ->
   forall u, (u<6)%nat ->
   let w:=StqFastTypeQBHeldSelectAlu.win u in
   WbRob.enabled (fst(s p)) w=true -> WbRob.rob_idx (fst(s p)) w=Z.of_nat row ->
   forall q, StqFastTypeQBHeldRelay.prior s p row u q ->
   NpcDeepLdIqFeed.src1 (fst(s q)) u=Bus.word (fst(s(S j))) 215200 /\
   NpcDeepLdIqFeed.src2 (fst(s q)) u=Bus.word (fst(s(S j))) 215215) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros Enc D n B.
 refine (Arithmetic.priority _ _ _ _ L E (PipelineArithmetic.normal _ _ _ _ L N E C) n B _).
 intros _. refine (PipelineArithmetic.readback _ _ _ _ L N E C _).
 rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
 exists c. split;[exact Enc|]. intros NZ. right. left. exact (D NZ).
Qed.
Theorem register_from_ports c :
 ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 ->
  let row:=RobPhysical.index (fst(s j)) i in
  forall t m, WbRobNonzero.allocated_lane s j row t m ->
  forall p, (S(S t)<=p<j)%nat -> WbRobTransition.clears s p row ->
  forall u, (u<6)%nat ->
  let w:=StqFastTypeQBHeldSelectAlu.win u in
  WbRob.enabled (fst(s p)) w=true -> WbRob.rob_idx (fst(s p)) w=Z.of_nat row ->
  forall q, StqFastTypeQBHeldRelay.prior s p row u q ->
  GprIqGrant.route s t m q (GprIqLayout.arg u) ->
  forall b, let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
  0<snd v<128 ->
  StqFastTypeQPlain.no_atomic s (S j) /\
  StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
  StqFastTypeQBHeldSeedOnce.pending s q (snd v)) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros Enc D. exact (PipelineArithmetic.window _ _ _ _ L N E c C Enc D).
Qed.
Theorem register_from_broadcast c :
 ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 ->
  let row:=RobPhysical.index (fst(s j)) i in
  forall t m, WbRobNonzero.allocated_lane s j row t m ->
  forall p, (S(S t)<=p<j)%nat -> WbRobTransition.clears s p row ->
  forall u, (u<6)%nat ->
  let w:=StqFastTypeQBHeldSelectAlu.win u in
  WbRob.enabled (fst(s p)) w=true -> WbRob.rob_idx (fst(s p)) w=Z.of_nat row ->
  forall q, StqFastTypeQBHeldRelay.prior s p row u q ->
  GprIqGrant.route s t m q (GprIqLayout.arg u) ->
  forall b, let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
  0<snd v<128 ->
  StqFastTypeQPlain.no_atomic s (S j) /\
  StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
  forall h,(S t<=h<q)%nat -> NpcDeepLdIqWakeAccount.response s (S t) (snd v) h q) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros Enc D. refine (PipelineArithmetic.broadcast _ _ _ _ L N E c C Enc _).
 intros NZ t m A p P Cl u U En Y q Q G b v V.
 destruct (D NZ t m A p P Cl u U En Y q Q G b V) as [R [W H]].
 exact (conj R (conj W (or_intror H))).
Qed.
Theorem register_all c :
 ExAlu.encoding x c ->
 CsrPathExact.required env s j i ->
 (bitSlice x 7 12<>0 -> PipelineRegisterWindow.inputs s j i x) ->
 PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros Enc CSR D. apply (CheckerOnly.check _ _ _ _ L).
 intros q Eq Warm. injection Eq as Eq. subst q.
 intros Ev Progress. right. right. left. right.
 destruct C as (F&A&M&V&K).
 refine (conj F (conj A (conj N (conj M (conj CSR _))))).
 right. refine (conj K (conj V _)). right. right. right.
 exists c. split;[exact Enc|]. intros NZ. right. right. exact (NpcDeepLdIqWakeWindow.immediate _ _ _ _ (D NZ)).
Qed.
Theorem zero_sources c :
 ExAlu.encoding x c ->
 bitSlice x 15 20=0 -> bitSlice x 20 25=0 ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes (fst(s(S j))) n.
Proof.
 intros Enc X Y n B.
 pose proof (PipelineArithmetic.normal _ _ _ _ L N E C) as Normal.
 refine (Arithmetic.priority _ _ _ _ L E Normal n B _).
 intros _. refine (PipelineArithmetic.readback _ _ _ _ L N E C _).
 rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)).
 exists c. split;[exact Enc|]. intros NZ. left. intro Tag.
 refine (NpcDeepLdIqReplay.from_issue _ _ _ _ _ _ L E N (proj1 Normal) Enc NZ Tag _).
 refine (PipelineRegisterGrant.issued _ _ _ _ c L E N Normal Enc _).
 intros t m A p P Cl u U En Z q Q G b v V.
 unfold v,PipelineRegisterReference.version,AddMove.version,StqDataVersion.rs2 in V.
 fold i x in V. rewrite X,Y in V. destruct b;cbn in V;lia.
Qed.
End RegisterExample.
```

### Store 四项断言

[PipelineStore.checked](HumaDutPipelineStore.v) 在同一个实际提交槽上联合证明 #18、#21、#22、#23。中断已被接受时直接应用中断证明。其他路径要求上述 RV32IM 请求限制和事件仲裁。无陷阱时，覆盖操作码既非 0x23 也非 0x2f 的指令，以及信号 89879 为零的 SB、SH、SW。只有后一种情况才要求地址响应和数据来源。下面的分项定理可用于范围更广或只需要部分结论的场景。

[PipelineEnable.checker18](HumaDutPipelineEnable.v) 对 Store 证明写入许可，对操作码既非 0x23 也非 0x2f 的指令证明不写入。它用 [PipelineRob.row](HumaDutPipelineRob.v) 把译码分类沿 ROB 行的写入、复位和保持传到退休拍。陷阱路径直接使用写入抑制，不要求上述编码。该定理不要求地址、位宽或数据正确。

[PipelineAddress.checker21](HumaDutPipelineAddress.v) 从 STQ 生命期和完成状态推出最后一次地址响应存在，沿队列保持区间推出提交地址。[Response.status](HumaDutStqFastTypeQBFResponse.v) 在写回时追溯故障记录，进而得到地址可用。写入时仍需要最后一次相关响应的地址等于参考地址。这一条件保留了实际地址计算与翻译的一致性义务。证明无需 rs2 数据。

[SingleClosed.history](HumaDutStqFastTypeQBSingleClosed.v) 用更早的响应事件归纳证明 STQ 控制历史。[SingleFinal.sources](HumaDutStqFastTypeQBSingleFinal.v) 因而只保留队列项无故障、相关的最后一次地址响应已解析、数据有对应生产者这三类条件。

[PipelineWidth.checker22](HumaDutPipelineWidth.v) 单独检查 Store 位宽。合法轨迹还需满足上述非原子请求范围，以及退休事件发生时的中断仲裁。它不需要上述三类 Store 数据通路条件。[SingleChecker.field](HumaDutStqFastTypeQBSingleChecker.v) 还证明在无陷阱且写入触发时，队列功能码等于指令 funct3、排除编码 3，信号 104019 给出对应位宽，未移位掩码与参考值相同。移位后的字节选通等式需要自然对齐。

提取掩码推论时可以直接复用 `PipelineWidth.instruction`。下例中 `L` 是到 `S j` 的合法轨迹，`N` 是 `StqFastTypeQNoA.rv32im s j`。令 `old := fst (s j)`、`st := fst (s (S j))`、`i := Slots.slot (env (S j))`。给定实际写入和无陷阱条件后，无需另外传入指令匹配或中断仲裁证明。

```coq
Example masks :
 Priority.event (env j) (env(S j)) old i -> LdEnable.trap old=false ->
 StqProtocol.fires st i=true -> StqFastTypeQBSingleChecker.masks old st i.
Proof.
 intros E T F. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as R.
 exact (proj2 (StqFastTypeQBSingleChecker.field _ _ _ _ L R
    (FrontRetired.pending _ _ _ _ P R) E T (proj1 (PipelineWidth.instruction _ _ _ _ L N E))) F).
Qed.
```

[PipelineWidth.checker23](HumaDutPipelineWidth.v) 与 #22 共用 `instruction`，在相同条件下再要求写入触发时满足 [data](HumaDutStqFastTypeQBFReplay.v)。其中 [Notify.past](HumaDutStqFastTypeQBFNotify.v) 通过 ROB 故障记录和退休无陷阱条件反推写回拍的 STQ 状态。[Replay.present](HumaDutStqFastTypeQBFReplay.v) 据此证明收到过写数据。rs2 为 x0 时可直接使用 `PipelineWidth.zero23`。非零时需版本和写入链一致。旧路径仍可用，它要求当前 STQ 项无故障、[同一 ROB 和队列编号重用时的历史条件](HumaDutStqFastTypeQBDClosed.v)，以及 [rs2 对应的分派标签和实际写入来源](HumaDutStqFastTypeQBDProducer.v)。位宽、掩码相等本身无法保证数据相等。

[PipelineStore.inputs](HumaDutPipelineStore.v) 通过 [Packet.reduce](HumaDutStqFastTypeQBFPacket.v) 将相同的地址响应和数据来源证明接入整机入口。旧路径的 [Control.reduce](HumaDutStqFastTypeQBDControl.v) 用实际分派字证明 rs2 编号和选择控制。当 rs2 为 x0 时，无需生产者证据，仍需排除当前项故障和先前代次的干扰。

[PipelineStore.replay](HumaDutPipelineStore.v) 还接受 [FwdTight.inputs](HumaDutStqFastTypeQBFwdTight.v)。非零 rs2 复用 CSR 的重命名版本证明。实际旁路命中时还需证明相应的选择优先级以及同标签生产者窗口。旁路广播可能早于写回仲裁成功，因此这里保留选择条件。

当旁路数据早于写回时，[HeldWideTime.replay](HumaDutStqFastTypeQBHeldWideTime.v) 沿四路 ALU 的实际寄存器和选择电路证明下一拍的写回值仍等于旁路数据。证明不要求给出 ALU 操作码。[HeldWideTime.prior](HumaDutStqFastTypeQBHeldWideTime.v) 保留原先按操作码和多拍保持证明的入口。

[HeldPacket.reduce](HumaDutStqFastTypeQBHeldPacket.v) 把上述证明接入 [StoreDecoded](HumaDutStoreDecoded.v)。延迟写回时用 `StqDataResolve.agrees` 证明实际 STQ 写数据在有效位宽内相等。旧的 `StqFastCombined.writer` 分支保留。两者都还需地址和位宽条件。

[PipelineSeed.reduce](HumaDutPipelineSeed.v) 进一步用 [HeldSeedOnce.reduce](HumaDutStqFastTypeQBHeldSeedOnce.v) 证明同一生产者只写回一次，排除同一代 ROB 项的整数与内存写回相互冲突。非零 rs2 的非原子请求范围延伸到 `S j`。[WakeLaunch.dispatched](HumaDutStqFastTypeQBWakeLaunch.v) 从分派及唤醒历史推出发射晚于分派，无需 `prior_safe`。[IqLoadMatch.memory](HumaDutCsrPathIqLoadMatch.v) 提供观察窗口内的访存写回归属。对非零物理号仍需证明旁路压力限制。快速旁路可按现有证据选择入口。可以证明发射时该物理号若有保留项就有快速旁路，也可以使用 [WakeStart.response](HumaDutStqFastTypeQBWakeStart.v) 或 [WakeAnswer.request](HumaDutStqFastTypeQBWakeAnswer.v)，仅在分派时已就绪或之后被唤醒且写回仍未完成时检查次拍的快速旁路。若继续等待且仲裁受阻，还需核对数据保持。

[PipelineQuiet.reduce](HumaDutPipelineQuiet.v) 由空闲表与架构 RAT 的版本关系排除 Store 的 rs2 标签在观察窗口内被其他 ROB 项重新占用。这个可选入口对非零 rs2 要求非原子请求范围延伸到 `S j`，并要求数据发射晚于分派，或提供 `prior_safe`。仍需起始状态、访存写回与旁路压力条件。原有 `PipelineSource.inputs` 入口只要求非原子范围到 `j`。

[PipelineSource.reduce](HumaDutPipelineSource.v) 从 STQ 分配和 ROB 存活区间找出 rs2 的重命名采样。它与 CSR 的 rs1 共用 [IqDependency.automatic](HumaDutCsrPathIqDependency.v)，并用 [FrontRetired.pending](HumaDutFrontRetired.v) 从非原子请求范围推出所需条件。无需为每个 rs2 单独提供重命名版本。[OnceWindow.resolve](HumaDutStqFastTypeQBHeldOnceWindow.v) 接受三种证据。仍在流水线中的生产者使用 ROB 保留和 pending 位清除，检查旁路拍及相邻两拍的并发冲突。已提交的标签使用引用计数和分配隔离。两条路径都要求窗口内的写回归属，也可直接给出同标签写回唯一性 `once`。[HeldRespond.reduce](HumaDutStqFastTypeQBHeldRespond.v) 还能用同一物理标签的实际写回来源建立窗口条件。[HeldOneIssue.unique](HumaDutStqFastTypeQBHeldOneIssue.v) 在同一 ROB 代次内证明发射拍和端口唯一，[HeldDest.owner](HumaDutStqFastTypeQBHeldDest.v) 恢复目的标签。仍须证明写回来自相应发射、生产者仍在等待、窗口内的访存写回归属与冲突排除。[HeldSlow.reduce](HumaDutStqFastTypeQBHeldSlow.v) 复用六路 ALU 发射历史和 CSR 串行归属，只有前四路中的乘除法输出仍须单独证明长延迟写回来源。[HeldIssued.reduce](HumaDutStqFastTypeQBHeldIssued.v) 进一步用实际执行流水线找出这四路的来源拍、端口和目的标签。仍需证明发射属于当前代次、写回前未重分配以及等待与访存条件。若旁路命中却未立即获选，窗口还须容纳下一拍，且下一拍的重定向不能冲刷这份数据。

联合证明还可选用 [ReadAt.reduce](HumaDutStqFastTypeQBDReadAt.v)。它沿重命名采样历史回读 rs2，要求采样时的源编号和整数选择正确。rs2 为 x0 时不需要生产者。非零时仍需证明同组旁路后的映射与退休版本一致，并核对写入该物理编号的数据来源。

### 复用队列和流水寄存器的历史

接入新流水级时，先选择要跟踪的一条记录，确定有效位、接收使能和随它一起采样的字段。对允许旁路的一级，先用选择器确定本次输出取自寄存器还是本拍输入。只有寄存器路径需要向前查找接收拍。

[PipelineSlotTrace.trace](HumaDutPipelineSlotTrace.v) 复用 [IssueHistory.latest](HumaDutIssueHistory.v) 查找最近一次接收，再用 [Pipeline.stable](HumaDutPipeline.v) 传递字段关系。实例只需证明单拍规则。若下一拍有效，要么本拍接收并写入新数据，要么原槽有效且保留旧数据。复位边界不能凭空产生有效项。接收拍可以同时释放旧项，保持区间严格排除接收拍与观测拍。

| 实例 | 接收信号 | 传递的关系 |
| --- | --- | --- |
| [六路整数执行槽](HumaDutStqFastTypeQBHeldStage.v) | 各路 `fire` | 发射包的 ROB 标签与物理目的号，及中间拍的 `held` |
| [停顿中的 ALU 数据包](HumaDutNpcDeepLdIqCarry.v) | 实际发射拍 | 用 `Pipeline.stable` 保持两个源操作数、运算控制等十个字段，逐路核对选择器 |
| [CSR 串行槽](HumaDutCsrPathSerialLive.v) | `CsrNormalSlotMux.load` | 选中拍等于 `last_load`，区间内电源有效且无全局冲刷 |
| [发射队列](HumaDutPipelineOccupancy.v) | 行级写入 | 直接使用同一个 `IssueHistory.latest`，再约束行号和写入顺序 |

[PipelineSlot.chronological](HumaDutPipelineSlot.v) 处理带直通的单槽顺序，要求单拍输出数加剩余占用数不超过输入数加原占用数。[PipelineOrder.compose](HumaDutPipelineOrder.v) 串联这些局部顺序证明。若仲裁允许乱序，应按生产者和标签追踪，不能直接套用 FIFO 全序。

[WakeHistory.reason](HumaDutStqFastTypeQBWakeHistory.v) 对 16 行 Store 数据发射队列按写入历史回溯。若当前行不等待，可能在写入时就已就绪，也可能由之后某拍对应物理号的唤醒总线命中。这一结论本身还不能推出发射时一定有快速旁路。

队列的行选择、FIFO 的顺序和容量、各单元的取消条件仍需分别核对电路。共享引理只处理选定槽上的时间关系。

### 串联两个带停顿的流水级

下面的 `slot` 将单拍更新规则封装成跨拍关系。`compose_stages` 只要求下一级接收时上一级确实有输出，允许上一级输出因停顿或冲刷而未被下一级接收。两个级的字段关系可以不同。结论保留中间交接拍，并可再次参与组合。对同拍直通路径应另用组合逻辑等式，这里的两个级各自至少延迟一拍。

```coq
From Stdlib Require Import Arith Lia.
From Huma Require Import HumaDutPipelineSlotTrace.
Section ChainExample.
Variable legal : nat -> Prop.
Hypothesis prefix : forall j, legal (S j) -> legal j.
Definition follows (src dst:nat->Prop) (rel:nat->nat->Prop) :=
 forall j, legal j -> 0<j -> dst j ->
 exists k, 0<k<j /\ src k /\ rel k j.

Lemma slot (live accept:nat->bool) run take held payload :
 (forall j, legal (S j) -> live (S j)=true ->
   PipelineSlotTrace.update live accept run take held payload j) ->
 follows take (fun j=>live j=true) payload.
Proof.
 intros Step j L J V.
 destruct (PipelineSlotTrace.trace legal live accept run take held payload
   prefix Step j L J V) as (k&K&T&X&_).
 exists k. exact (conj K (conj T X)).
Qed.

Lemma compose_stages (src give take dst:nat->Prop) left right :
 follows src give left -> follows take dst right ->
 (forall q, legal q -> take q -> give q) ->
 follows src dst (fun k j=>exists q, k<q<j /\ left k q /\ right q j).
Proof.
 intros First Second Wire j L J V.
 destruct (Second j L J V) as (q&Q&T&Y).
 assert (U:legal q).
 { assert (H:q<=j) by lia. clear -H L prefix.
   induction H;[exact L|apply IHle, prefix, L]. }
 destruct (First q U (proj1 Q) (Wire q U T)) as (k&K&A&X).
 exists k. split;[lia|]. split;[exact A|].
 exists q. split;[lia|exact (conj X Y)].
Qed.
End ChainExample.
```

### 新增一条跨级字段性质

先确认字段与指令是否共用译码、重命名的使能和复位。若共用，可按下表选择入口。

| 需要传递的性质 | 可用入口 | 实例 |
| --- | --- | --- |
| 一个字段或同步采样的字段组与指令之间的关系 | `PipelineTransport.send` | [GPR 写许可](HumaDutGprPermit.v) 和 [目的寄存器四字段](HumaDutGprPositiveReplay.v) |
| 性质还依赖取指故障位 | `PipelineFault.sent` | [Store 位宽](HumaDutStqFastTypeQBWidthSent.v) 和 [整数运算选择](HumaDutGprOpTrace.v) |
| 操作码、五位类型和故障位的关系需一直传至退休槽 | `PipelineKind.selected` | [分支](HumaDutPipelineClass.v) 和 [访存](HumaDutStqFastTypeReplay.v) |

以 Store 位宽为例，实例先证明 `safe x v f`，即操作码为 35 且故障位为 0 时，三位字段 `v` 等于指令的 funct3。以下调用把该性质传至分派总线。

```coq
exact (PipelineFault.sent (fun st l=>slice st (single (raw l)) 3)
  db rb wb safe zero raw_ok latchD latchR dispatch start env s j i).
```

`zero` 处理清零包，`raw_ok` 检查实际组合电路。`latchD` 给出译码寄存器更新，`latchR` 给出重命名寄存器与上一拍总线的关系，`dispatch` 给出分派总线的输入选择。最后由实际类型 6 推出操作码与故障位条件，见同文件中的 `accepted`。若还需保持到 ROB，可将清零包和八路分派上的结论交给 `PipelineRob.row`。

若某级需要额外判断，如 [CSR 目的寄存器标记](HumaDutCsrPathMarkReplay.v)，可单独用 `pipeline_stage` 和 `pipeline_cases`。译码观察 `legal (S j)` 的寄存器输出，重命名观察 `legal j` 的输入总线。

若还需要跟踪发射，先用 `IssueHistory.latest` 找到最近一次写入，再以 `Pipeline.stable` 传递字段关系。比较 [整数队列](HumaDutGprIqHistory.v) 和 [分支队列](HumaDutNpcDeepIqHistory.v) 时，注意写发生在 `S t` 边沿，保持区间从 `S (S t)` 开始。各自的端口选择、槽位范围和字段投影仍需从电路证明。

## 整机轨迹

[HumaDutUnique.v](HumaDutUnique.v) 用二进制树逐页检查 362,161 个内部驱动和 567 个输出目标互不重复。[HumaNativeSweep.v](HumaNativeSweep.v) 从 VerilRocq 固定点提取成功求值的组合赋值。即使输入映射有重复键，写入仍会更新同名键的全部出现位置。[HumaDutDecl.v](HumaDutDecl.v) 证明声明存在。

### 合法输入与执行存在性

[Validation.execution](HumaDutValidation.v) 对每个初始状态和输入序列构造同一条轨迹，适用于任意长度的前缀。[输入条件](HumaDutEnvironment.v) 只要求初始时序状态已定义、首拍复位为低、前缀内输入按位宽定义。生成的 `assume_ports` 为空。满足这些条件当且仅当构造的前缀合法。任何其他合法执行在该前缀的每个快照上都与之相同，包括尚未写入的时序更新。

- [DutCycle.cycle](HumaDutCycle.v) 通过组合拓扑及第二轮求值得到不动点。[Advance.advance](HumaDutAdvance.v) 从时钟更新证明标量和 RAM 各地址保持位宽与定义性。
- [DutExistence.unbounded 和 release_reset](HumaDutExistence.v) 证明任意合法前缀可延长至无限执行，并给出一条首拍复位、后续持续运行的轨迹。这里没有证明一定出现有效退休。
- [ResetSafety.safe](HumaDutResetSafety.v) 证明复位拍和紧接的一拍满足全部 146 项断言。这些拍没有有效提交。其他拍的对齐和历史条件仍需证明。

[ResetFifthSafe.window](HumaDutResetFifthSafe.v) 已从合法轨迹和复位信号证明复位当拍至随后第四拍全部 146 项成立。其中第 112 项依赖对写回路径的单独证明。第五拍的 71 个 checker 断言则由 [ResetFifth.disabled](HumaDutResetFifth.v) 排除活动槽。

### 触发时刻与八槽采样

[HumaDutInput.v](HumaDutInput.v) 从轨迹提取顶层输入。[HumaDutGuard.v](HumaDutGuard.v) 证明所有 71 个 checker 报告使能都蕴含公共条件 `PhysicalGuard.active`，各自还可能有额外条件。[HumaDutRetire.v](HumaDutRetire.v) 证明初始拍及复位时全部 71 项均不会报告。[HumaDutEdge.v](HumaDutEdge.v) 证明标量寄存器跨拍更新。[HumaDutEdgeRetire.v](HumaDutEdgeRetire.v) 的 `active_iff` 给出了第 j+1 拍公共条件的充要条件，要求第 j 和 j+1 拍的 reset_n 均为 1，并且第 j 拍节点 58583 的 ROB 掩码中，第 j+1 拍输入 20 选中的位为 1。由此也能排除复位释放首拍的报告。

[HumaDutSlots.v](HumaDutSlots.v) 和五份 SlotsBank 表用真实方程证明 19 列的拼接、移位与选择。[HumaDutCapture.v](HumaDutCapture.v) 与 Capture0–3 将其中的指令、PC、nextpc、写使能、写地址和两组访存信号共 13 列、104 个寄存器追溯到前一拍输入。store 位宽来自四位字节数的低三位乘 8。GPR 写回数据另由 [PRF 读口](HumaDutPrf.v) 追溯到前一拍 ROB 的物理寄存器号，[PRF 写入历史](HumaDutPrfHistory.v)可恢复实际数据，仍需证明生产指令及旁路时序正确。

### 整机物理端口的条件证明

[Validation.execution](HumaDutValidation.v) 在 [Refinement.prefix](HumaDutRefinement.v) 的基础上，只对编号至少为 5 且最近五拍均已退出复位的拍要求 `Refinement.prepared`。在此前提下，146 个端口的前缀安全性等价于编号至少为 5 且最近五拍均已退出复位的拍满足 58 项诊断的状态或历史条件。前拍 FTQ 不变式可以直接用于本拍的对齐证明。仅验证 71 个 checker 断言时可用同文件的 `Refinement.on_trace`，需要本拍对齐和前拍的 113 条件。

[RobDone.event](HumaDutRobDone.v) 从合法提交事件证明没有待处理的误预测、所选槽小于计数，非中断提交的每个前缀槽均已完成。中断只提交槽 0，允许头槽尚未完成。[RobCursor.event](HumaDutRobDoneCursor.v) 从复位证明头指针及其两级独热选择相符。[RobPhysical.event](HumaDutRobDonePhysical.v) 把许可下推到旋转后的实际物理行，非中断时前缀每个槽的三个 pending 位均为零。[RobCapacity.on_trace](HumaDutRobDoneCapacity.v) 从复位归纳证明占用量及占用量与本拍入队数之和均不超过 128。

**普通算术指令的退休结果**

[Arithmetic.priority](HumaDutArithmetic.v) 在有效退休、无异常和冲刷、指令来源及分派一致等条件下处理 OP、OP-IMM、LUI、AUIPC。17–23 检查两侧访存未使能时的行为，24 检查顺序 nextPC，62–68 检查通用寄存器控制。69–70 的非零目的寄存器数据需要额外证据。可用 [ArithmeticRoute.delivery](HumaDutArithmeticRoute.v) 从执行历史推导，其他路径保留 `Arithmetic.value_ok`。完整的 71 项还需地址转换条件及末槽 SEIP 条件。对于具体运算的写回证据，见 [GPR](HumaGpr.md)。

[ArithmeticRoute.total](HumaDutArithmeticRoute.v) 证明每个合法算术编码都选中匹配的运算类别。[ArithmeticRoute.priority](HumaDutArithmeticRoute.v) 对第 69、70 项按该类别要求操作数、控制和写回历史。对寄存器移位和比较，[ArithmeticMask.derive](HumaDutArithmeticMask.v) 从退休指令与实际分派包的对应关系推出 ROB 等待写回位。编码覆盖不保证在所有轨迹上均能满足这些历史条件。

[OrdinaryEntry.quiet](HumaDutOrdinaryEntry.v) 从无冲刷和中断仲裁条件 `IrqWinner.admits` 推出 DUT 无陷阱及参考端无中断。[CheckerOnly.ordinary](HumaDutCheckerOnly.v) 的算术和 Store 分支已消去参考端同步异常汇总信号 99521，保留以下条件。

- [FaultPage.arithmetic](HumaDutFaultPage.v) 在退休、无参考中断、翻译记录及合法算术编码成立时，证明 99521 为零等价于 DUT 取指记录的页错位为零。[FaultLegal](HumaDutFaultLegal.v) 将写回译码命中映射到 60 个合法指令选择信号。[FaultArithmetic](HumaDutFaultArithmetic.v) 分别验证取指、访存、控制转移、系统指令及非法编码路径，再通过 [FaultVector](HumaDutFaultVector.v) 合并全部 12 个输入。
- [FaultStore.clear](HumaDutFaultStore.v) 对 SB、SH、SW 将同步异常条件等价改写为无取指页错、数据虚拟地址按访问宽度对齐，以及数据侧页表检查通过。[FaultData.vector](HumaDutFaultData.v) 对已接受的合法 Load 和 Store 均成立。当前数据访问许可由网表中的页表遍历层级和叶项检查位给出，仍需验证这些位对应的页表历史。

**同一条普通 Store 的退休结果**

[StoreDecoded.checker](HumaDutStoreDecoded.v) 在合法轨迹、所选槽的退休事件和普通 Store 历史条件下，给出全部 71 项 checker 断言。该证明只针对 SB、SH、SW，不代表其他指令或异常 Store 已经覆盖。具体分层见 [StoreBank](HumaDutStoreBank.v)。

| 原编号 | 需要的条件 |
| --- | --- |
| 0–1 | 指令匹配与采样，由普通 Store 条件推出 |
| 2–11 | 额外要求 [Refinement.translation](HumaDutRefinement.v)，包括取指与数据翻译历史 |
| 12–70 中除 37、51 外的各项 | 只用普通 Store 的退休条件。12–16 仅证明普通 Store 不触发屏障 |
| 37、51 | 另要求末槽采样时外部 SEIP 注入不改变原位，两个编号共用比较逻辑 |

`StoreDecoded.decode` 将 ROB 类型等于 6 等价改写为[GprOriginCommit.consistent](HumaDutGprOriginCommit.v)，即分派包非零或该槽并非恢复时扩展出的条目。其他退休条件保持不变。[StqFastTypeNormal.clear](HumaDutStqFastTypeNormal.v) 已从退休事件及无陷阱条件推出取指页错位为零。[GprNoRd.all](HumaDutGprNoRd.v) 独立覆盖 Store 和 Branch 的 62–70 项，只要求在退休事件上取到相应操作码且分派指令和取指记录一致。

[StoreDecoded.issued_packet](HumaDutStoreDecoded.v) 还可从重定向历史、[StqFastTypeQOwned.contract](HumaDutStqFastTypeQOwned.v) 和 [StqFastTypeQTag.generation](HumaDutStqFastTypeQTag.v) 恢复队列许可。该分支利用 ROB 的 G1 下降沿和 STQ 完成响应推出写入事实，仍要求分配游标对齐、排除同标签的分支响应、保证所选项属于当前分配且未被复用。

[StoreDecoded.issued](HumaDutStoreDecoded.v) 的 RV32IM 路径用 [StqFastTypeQNoA.rv32im](HumaDutStqFastTypeQNoA.v) 排除此前被接收且请求 STQ 的原子指令。由实际操作码推出队列中没有原子分派。[StqFastTypeQRProof.ordinary](HumaDutStqFastTypeQRProof.v) 从复位归纳 STQ 的占用量、提交数和未完成项对应的 ROB 位置、类型及顺序。八路提交匹配和写回状态共同推出已提交位置已完成。无需逐项提供存活、计数或未复用证明。[StqFastTypeQBProtocol.ordinary](HumaDutStqFastTypeQBProtocol.v) 将误预测后的保留数量归结到分支掩码的实际写入和清除历史。[StqFastTypeQBSequence.marked](HumaDutStqFastTypeQBSequence.v) 把环形队列中的前后关系化为分派时间及同周期槽号的次序。[StqFastTypeQBLife.ordinary](HumaDutStqFastTypeQBLife.v) 进一步跟踪分支标签分配、八路授权和掩码寄存器 236997 的更新。[StqFastTypeQBDispatchOrder.ordered](HumaDutStqFastTypeQBDispatchOrder.v) 证明同组指令即使被阻塞并分多拍送出，分派拍和槽号的先后次序仍与译码顺序相符。

[StqFastTypeQBJointRedirect.maintained](HumaDutStqFastTypeQBJointRedirect.v) 将 RV32IM 下的分支恢复和 Store 队列按周期联合归纳。更早周期的分支响应正确性先推出当前队列窗口，窗口再排除 STA 提前清除 BRU 的等待位，配合 IQ 不会重复发射推出当前分支响应正确性和下一拍恢复窗口。此路径无需外部提供 `RobHistory.redirects` 和 `QBranch.sound`。[StqFastTypeQBGrantAt.align](HumaDutStqFastTypeQBGrantAt.v) 从真实分支授权位推出标签空闲和授权唯一。仍需标签与分派关联、清除与恢复时的掩码保留，并排除先前的原子请求。

在带重定向的路径中，`RobHistory.valid_redirect` 排除了恢复时虚增的行，直接给出分派来源一致性。[CommitNoFlush.clear](HumaDutCommitNoFlush.v) 从退休许可和未冲刷信号 89879 推出八个退休槽各自的 ROB 第 5 位为零。[StoreDecoded](HumaDutStoreDecoded.v) 的普通路径据此消除了第 0 槽的额外保护条件。一般内存接口仍保留冲刷情形，Load 路径本身不使用这项 Store 条件。

[Store 写入历史](HumaDutStqFastTypeQBPayloadControl.v) 将 STQ 位置的生存区间用于地址、宽度和数据。合法区间内，命中的 STA 和 STD 必来自上一拍发射，且携带同一 ROB 和 STQ 编号。[StdControl](HumaDutStqFastTypeQBStdControl.v) 在 RV32IM 路径用实际 ROB 完成通知推出 STD 到达，并从发射记录推出 RMW 位为零。[SourceControl](HumaDutStqFastTypeQBSourceControl.v) 追溯三路 DTLB 返回和虚拟地址条目，消除了单独的虚拟地址有效前提。[WidthControl](HumaDutStqFastTypeQBWidthControl.v) 从分派指令 funct3 和 64 行更新历史推导宽度，要求实际参与写入的来源属于本次 STQ 分配。[WidthLatest](HumaDutStqFastTypeQBWidthLatest.v) 从三层选择器互斥性推出唯一来源及 ROB、STQ 双标签匹配。[SingleControl.from_sources](HumaDutStqFastTypeQBSingleControl.v) 复用发射队列保持和清除证明，排除同一代 STA 重发。[SingleWindow.history](HumaDutStqFastTypeQBSingleWindow.v) 允许为每个 STA 发射来源选择一种证明，分别利用小于 16 拍且无缩短重定向、ROB 分配量上界或逐拍的 ROB 存活条件排除旧代同标签命中。仍需建立所选窗口条件、排除页错，并核对地址响应和 STD 数据来源。

[StoreRetirement.priority](HumaDutStoreRetirement.v) 对 SB、SH、SW 联合证明编号 17–24 和 62–70。要求合法执行、所选槽发生退休事件、无陷阱或冲刷、指令来源及匹配、ROB 类型和队列许可、地址及数据的写入历史满足 `normal`。第 67 项通过 [GprPermit.no_write](HumaDutGprPermit.v) 从译码和重命名历史推出禁写。无需另外假设 GPR 禁写，也无需先证明其他 54 个 checker 断言。

同文件的 `effects` 证明 GPR 写使能为零且 nextPC 为 PC 加 4 后截取低 32 位。`samples` 证明 103987 上的写使能为 1，103992、104019、104048 分别采到物理地址、位宽及队列数据，并对照参考 rs2 检查低位有效数据。`outputs` 验证掩码、字节选通和移位数据。辅助输出只反映观察逻辑，不能据此断言缓存或 AXI 已完成一次写入。

**单项 Store 断言**

[StoreSingle.on_trace](HumaDutStoreSingle.v) 将 18、21、22、23 分别归结到提交与许可、物理地址、功能码位宽、有效数据位。证明 18 可单独用 `enable`，只需要仲裁和非陷阱路径下的译码、首槽保护及队列许可。拒绝取指、非 Store 或故障时，`disabled` 直接给出 21–23。[StqFastOrigin.reduce](HumaDutStqFastOrigin.v) 把地址历史及数据旁路接到整机入口。即时和延迟旁路可同时命中，[StqFastMixed.simultaneous](HumaDutStqFastMixed.v) 给出按有效位宽比较时的精确条件，即延迟数据不能额外置位。[StqFastOwner](HumaDutStqFastOwner.v) 连接同组和更早提交的生产者。仍需核对 ROB 归属和写回许可。

**分支与 CSR 的历史条件**

[NpcDeepDispatch.reduce](HumaDutNpcDeepDispatch.v) 把普通控制转移的 nextPC 归结到退休队列字、发射通道及 FTQ 指针。两路 BRU 和八个退休槽共用 512 个 PC 表项。若行号与槽号相同且期间没有重写该行，[NpcDeepStable.unchanged](HumaDutNpcDeepStable.v) 从八级写掩码证明 PC 和指令长度位保持。已排除五个独立功能单元的覆盖。无 BRU 命中时只需排除三个 STA 端口，有命中时仍需排除后续十一个端口对该行的覆盖。[NpcDeepRob.decoded](HumaDutNpcDeepRob.v) 由退休事件和控制转移类型推出 212 位分派包中的指令、类型和符号扩展立即数，条件分支还推出 funct3。[NpcDeepPickNext.reduce](HumaDutNpcDeepPickNext.v) 从最后一次 ROB 分配、8 路到 5 端口的分派以及 32 行发射队列推导立即数、分支类型、FTQ 索引和 JAL/JALR 的源选择。仍需同一队列行的写入和读出命中且期间未被覆盖、合法编码、条件分支比较、JALR 操作数以及适用的 FTQ 保持条件。

分派行查询在越界时默认返回第 0 路。早期全称条件遗漏了 `m < 8`，会把不存在的端口也算成第 0 路，导致该路可能无法满足前提。当前路径带有范围约束，[NpcDeepPickUnique](HumaDutNpcDeepPickUnique.v) 证明非零包的有界来源唯一，并单独处理第 0 路。

[NpcDeepLifeOrdered.reduce](HumaDutNpcDeepLifeOrdered.v) 从两路 BRU 发射反推 IQ 读行、最后一次写行及分派。短窗口可用每拍至多分配八项和 128 项的容量界。长等待路径从初始 G1 位和等待期间不可退休推出保留，仍需恢复不越过该行并排除更早的同编号 BRU 或 STA 清除。[NpcDeepEpochNext.reduce](HumaDutNpcDeepEpochNext.v) 新增一条替代路径，利用 IQ 单次发射证明排除更早的同编号 BRU 完成，仍需排除 STA 清除和保证恢复后该行保留。

[NpcDeepJointNext.reduce](HumaDutNpcDeepJointNext.v) 对普通 BRU 路径使用同一个 Store 队列窗口，消去三路 STA 对分支结果的后续覆盖条件。仍有其他写回端口、分支恢复保留、FTQ 行稳定以及操作数条件。

[CsrPathProgress.replay](HumaDutCsrPathProgress.v) 在普通写 CSR 时从实际执行使能、复位与冲刷历史反推独占 ROB 头、IQ 行和写缓冲。只读路径在 CSR 退休且缓冲有效时，要求最近写入到本次退休之间无中间冲刷。有关中断遗留写入的定向仿真见 [CSR 记录](HumaCsr.md)。[CsrPathLink.policy](HumaDutCsrPathLink.v) 限于参与该证明的 CSR 地址，非立即数路径仍需物理操作数一致，置位或清位路径要求最近一次有效 MISA 写入的 MXL 不等于 2。


[CsrPathExact.masks](HumaDutCsrPathExact.v) 在普通退休条件下证明第 37、51 项各自等价于同一项历史条件。只有 ROB 提交计数等于槽号加一，且外部 SEIP 注入有效时，才要求注入值等于先前值。[CsrPathCommand.history](HumaDutCsrPathCommand.v) 从复位、CSR 命令和外设注入重建这一位。[CheckerOnly.irq_history](HumaDutCheckerOnly.v) 在中断路径也使用该历史。已有 SEIP 差异仍保留在 [CSR 记录](HumaCsr.md) 中。 在通用 CSR 路径上，[CsrPathCommit.bank](HumaDutCsrPathCommit.v) 将第 37 项化为软件写入后的 SEIP 与有效外部输入一致。[CsrPathCommit.masks](HumaDutCsrPathCommit.v) 证明第 51 项也有同样的充要条件。[CsrPathBank.reduce](HumaDutCsrPathBank.v) 把第 34、37、39、40、41、45、46、47、48、52、53 项中适用的通用写入路径合并到请求和授权条件。[CsrPathLink.align](HumaDutCsrPathLink.v) 由退休控制和发射记录推出请求与授权一致。[CsrPathBundle.reduce](HumaDutCsrPathBundle.v) 通过 64 行发射队列恢复 ROB 编号、命令、立即数、立即数选择和地址。仍需发射记录存在、队列路径、指令类别及寄存器操作数的物理标签或实时旁路生产者。读改写还要求 misa 历史，EPC 的低位差异单独保留。

**整机对齐条件的来源**

- [FrontOccupied.maintained](HumaDutFrontOccupied.v) 从复位证明前后端 FIFO 的写指针等于读指针加占用量模 8，所有在队位置都有写入记录。[FrontOrigin.allocated](HumaDutFrontOrigin.v) 跟踪旁路、停顿保持和八个 valid 位，证明时间索引大于零的 FTQ 写入必定来自已发送的前端组。`CheckerOnly.ordinary` 允许用退休槽引用行在索引 1 至 j−1 间发生过任意一次写入来建立来源，无须指定哪次写入最新。分派指令与 FTQ 取指内容匹配仍须单独证明。
- [MatchFtqOrigin.reduction](HumaDutMatchFtqOrigin.v) 将取指匹配等价地化为实际分派写入历史和 FTQ 分配写入历史的同源性。未写过的 FTQ 行保留初值，不假定为零。只需读寄存器断言时，[GprRead.on_trace](HumaDutGprRead.v) 将 63、65 降到被读的五位源编号一致。66 仅要求两个参考读口都启用且编号相同时，DUT 两个源编号也相同。
- [GprCommit.equivalent](HumaDutGprCommit.v) 将 67–70 归结为有效目的编号和执行数据两项。前者要与 FTQ 译码一致，后者仅在写非零寄存器时才需等于参考计算值。[ExLoadReplay.on_trace](HumaDutExLoadReplay.v) 将四路访存数据还原为 LDQ、当拍响应或 SC 结果。[GprInteger.reduce](HumaDutGprInteger.v) 可用六路执行包、标签对应、无重分配和目标唯一写入来证明。旧的 PrfStep 路径也可以使用。
- [MemOrigin.reduce](HumaDutMemOrigin.v) 将 Store 队列许可、写回和数据回放接入访存条件。控制状态来自 64 项 STQ 的更新历史。[数据来源](HumaDutStqDataIssue.v) 追溯三路执行寄存器、物理寄存器读取、18 个写回口与 27 个即时旁路口。[Load 回放](HumaDutExLoadResolve.v) 追到最后一次命中 ROB 号的写回所用的 LDQ 地址和宽度。[Store 源寄存器](HumaDutStqDataVersion.v) 对同拍前槽的标签覆盖按提交顺序处理。[首槽冲刷](HumaDutSqNextGeneration.v) 追到最近分配后四个 LDQ 口的二次违例。仍需证明队列归属、有效地址、宽度及相应源数据与退休时的指令相符。
- [PclenNext.reduce](HumaDutPclenNext.v) 对 JAL、JALR 和六条条件分支使用 FTQ 指令的立即数与 32 位运算。两路 BRU 写入已追到 128 行物理 ROB 和提交选择。[来源计算](HumaDutNpcNextOrigin.v) 已按真实优先级处理重新分配和低 16 路覆盖，仍需证明能找到有效 BRU 来源且操作数匹配。冲刷重定向和顺序路径的 RVC 条件也仍需证明。
- [ModeNextPolicy.exact](HumaDutModeNextPolicy.v) 将第 27 项的路由降到异常委派或 ROB 类型与返回指令的对应。[CsrNormalMasked.reduce](HumaDutCsrNormalMasked.v) 处理六个异常寄存器、状态与中断掩码等字段，从执行缓冲回溯实际命令和操作数。参考六条命令和 zimm 已对应提交指令，仍需执行与退休同源、置位和清位操作的旧值、EPC 低位与事件特有的条件。
- [WalkMode.refine](HumaDutWalkNextMode.v) 从生成网表恢复四个页表请求、地址、FTQ 页号及故障。Bare 下可用 [WalkFtq.on_event](HumaDutWalkNextBareFtq.v) 的 I-cache 响应历史和地址对齐条件代替 PTE 条件。[PtwPair.child_response](HumaDutPtwNextPair.v) 将下级命中响应追到相同标识的读请求和父 PTE，核对下级读地址。[PtwObserved.client_trace](HumaDutPtwNextObserved.v) 将两个客户端的有效响应追到历史授权。启用 Sv32 时仍需把真实页表遍历、TLB 记录和退休记录相连。
- [FenceFetch.contract](HumaDutFenceNextFetch.v) 已从提交电路导出槽限制和 order 掩码。剩余条件是 FENCE、FENCE.I 以及获准的 SFENCE.VMA 编码对应正确的 ROB 类型且没有同步异常。

底层 [Retirement.on_trace](HumaDutRetirement.v) 使用 [Upstream.on_trace](HumaDutUpstream.v) 和 [PhysicalChecker.assemble](HumaDutChecker.v) 合并整机 `checker_ports` 的 71 个条件断言。前提是 `DutTrace.legal` 和 `Retirement.aligned`。后者只在上一拍发生对应 ROB 事件时要求 `Retirement.contract`。表中右列概括尚未从复位归纳得出的条件。判定 load 和 store 时使用同一个 [异常向量证明](HumaDutLdRefine.v)，覆盖 LB、LH、LW、LBU、LHU、SB、SH 和 SW。双方仲裁一致且发生陷阱时，不要求本次访存的队列历史或数据。

[IrqCoverage.all_ports](HumaDutIrqCoverage.v) 在合法轨迹上证明中断场景的 **71 项 Checker 断言**。其余前提全部作用于源拍 j，结论检查报告拍 j+1。具体要求为 DUT 已接受中断、[IrqSources.domain](HumaDutIrqSources.v) 成立、目标级 TVEC 采用直接或向量模式、所选 FTQ 的 PC 为偶数，以及外部注入不改变原 SEIP。无需额外假设 Checker 接受中断、后态相等或报告槽有效。[Refinement.aligned](HumaDutRefinement.v) 在这条路径上免除普通流水线契约。此定理不覆盖其余 75 项适配器诊断。

在不满足全部条件时，可按下表复用较弱前提的定理。表中均要求合法轨迹和 DUT 接受中断。中断方向一致由旧 CSR 的请求满足 [IrqExact.aligned](HumaDutIrqExact.v) 表示，方向与原因码同时一致由 IrqSources.domain 表示。

| Checker 编号 | 额外条件 | 依据 |
| --- | --- | --- |
| 0–23、25–26、28–32、34–36、42–44、46、52–61、62–70 | 无 | [IrqPolicy.interrupt](HumaDutIrqPolicy.v) |
| 38、50 | 无 | [IrqMasks.ports](HumaDutIrqMasks.v) |
| 37、51 | 外部注入保持 SEIP | [Seip.stable](HumaDutSeip.v) 与 IrqMasks.ports |
| 27、33、49、41、48 | 方向一致 | IrqPolicy.interrupt、[StatusStep.ports](HumaDutStatusStep.v)、[TvalStep.ports](HumaDutTvalStep.v) |
| 39、47 | 方向一致，仅目标级需要 PC 偶对齐 | [EpcStep.ports](HumaDutEpcStep.v) |
| 40、45 | 方向与原因码同时一致 | [CauseStep.ports](HumaDutCauseStep.v) |
| 24 | 直接模式下方向一致，向量模式下方向与原因码同时一致 | IrqPolicy.interrupt |

[IrqWindow.event](HumaDutIrqWindow.v) 和 [IrqExact.accepted](HumaDutIrqExact.v) 在报告拍推出参考也接受中断。[IrqFront.front](HumaDutIrqFront.v) 证明此时取指、页表读口和屏障不要求正常执行的历史条件。同步异常下可用 [DirectTrap.ports](HumaDutDirectTrap.v)，需要共同仲裁、诊断 113 和路由条件。详见 [中断与陷阱](HumaCsr.md)。

[GprSplit.on_trace](HumaDutGprSplit.v) 按断言编号拆开读、写使能、写地址、写数据的前提。62、64 和 DUT 接受中断时均无需额外的对齐条件。其余情况下，63、65、66 仅在参考接受取指时要求指令匹配。67、68 只用下述地址条件。69、70 共享一条[写入历史证明](HumaDutGprData.v)，仅在参考有效目的编号非零时需要。它们不依赖 ROB 写使能或写地址相等，也无需单独假设 ROB 指令匹配和陷阱仲裁。参考写回值经 [RefBank.on_trace](HumaDutRefBank.v) 同时给出 x1–x31 的选中后态。

[GprSplit.no_write](HumaDutGprSplit.v) 从 42 个实际写回项的操作码与 CSR 编码证明写回候选范围。候选范围外或 rd 域为零时可直接排除 68–70。特别地，操作码 15 和操作码 115 且 funct3=0 均在范围外，覆盖 FENCE、FENCE.I 和 SYSTEM 非 CSR 类，即使 rd 域不为零也成立。67 仍需 ROB 禁写。

[GprTrace.on_trace](HumaDutGprTrace.v) 单独处理 62–70，无需 store、CSR 后态或 nextPC 契约。62、64 仅需合法轨迹。其余断言在 DUT 接受中断时也无需其他条件。非中断提交时，63、65、66 在参考接受取指时要求 ROB 与 FTQ 指令相同。67–70 的联合入口要求仲裁一致，同步异常时检查 EBREAK 禁写条件，普通执行时还需指令匹配及 [PrfStep.contract](HumaDutPrfStep.v)。

[GprAddr.on_trace](HumaDutGprAddr.v) 为 67、68 提供更弱的独立前提。用 FTQ 指令、参考接受位、陷阱位及写回表计算有效目的编号 r，禁止写入时 r 为零。67 要求 ROB 有效写使能等于 r 非零。68 仅在 r 非零时检查 ROB 目的编号低五位等于 r。两者均无需 PRF 数据、ROB 指令匹配或另行假设陷阱仲裁一致。上述 ROB 条件仍需从流水线证明。

[NoWriteTrace.on_trace](HumaDutNoWriteTrace.v) 单独处理 FTQ 取指字满足 `NoWrite.skip` 的拍，包括操作码为 35 或 99、或位 11–7 全零。[NoWrite.supplied](HumaDutNoWrite.v) 对 51 个比较器的五类输入逐项检查低七位。第 68–70 项在合法轨迹上由参考目的寄存器为零和报告使能关闭推出，不依赖 ROB 指令匹配、仲裁或 PRF 数据。第 67 项仍需在提交事件上证明对应的 ROB 写掩码为假。

[RdStep.reduce](HumaDutRdStep.v) 在普通提交时用 ROB 指令索引[写回表](HumaDutRdPlan.v)。[RdDecode.compare](HumaDutRdDecode.v) 核对 51 个指令比较器，[RdLookup.chosen](HumaDutRdLookup.v) 将参考选择树化为 42 个写入节点。六条 CSR、五条 load 和 JAL、JALR 仍需检查各自的额外门控。其余 29 个节点只按指令匹配。除已跳过的指令外，未选中数据时要求 ROB 禁写，选中时要求 ROB 位 85 置位、异常和位 86 清零、目的编号等于 rd，且 PRF 值与选中数据相同。此处仍需从流水线推导这些条件。

[UStep.equivalent](HumaDutUStep.v) 在正常退休路径将四条指令的参考写回值化为 ROB 指令与同槽前一拍 PC 的函数。[UChain.chain](HumaDutUChain.v) 排除立即数树上 39 个抢先命中的条件。[UData.immediate](HumaDutUData.v) 证明 LUI、AUIPC 共享指令高 20 位左移 12 位的值。AUIPC 对该值和 PC 作 32 位模加。[UJump.accepted](HumaDutUJump.v) 借助无异常的重定向证明处理 JAL 与合法 JALR 的对齐门控，链接值为 PC 加 4 后取低 32 位。非法 JALR 功能码不产生参考写回。

[PrfStep.equivalent](HumaDutPrfStep.v) 在合法轨迹上将 PRF 读值相等化为[最近一次写入](HumaDutPrfWriter.v)产生所需数据。标签零总是返回零。其余标签按 7 位 ROB 物理目的编号索引 128 个寄存器。[PrfEdge.advance](HumaDutPrfEdge.v) 和 [PrfHistory.edge](HumaDutPrfHistory.v) 核对寄存器更新、保持与复位。历史包含退休源拍发生的写入，复位作为写零处理。[ArbEnable.exact_write](HumaDutArbEnable.v) 核对 128 个寄存器各自的 18 路匹配与按位或合并，不要求独热。[ArbIssue.on_trace](HumaDutArbIssue.v) 排除目的标签固定为零的八路，追溯其余十路的有效位、目的写使能、冲刷和分支依赖掩码。[ArbHistory.equivalent](HumaDutArbHistory.v) 把最近一次写入表示为执行信号及后续无覆盖的历史。[ArbProducer.on_trace](HumaDutArbProducer.v) 允许同拍多路写入同值及后续同值覆盖。也可通过 [ArbReplay.exact_value](HumaDutArbReplay.v) 精确回放各拍复位和十路结果，保留冲突时按位或的行为。[ArbExec](HumaDutArbExec.v) 核对全部十路目的标签和数据选择。[ArbInteger](HumaDutArbInteger.v) 证明六个整数端口中仅 0 号能选择 CSR 读数据，其他五个端口直接读 winner 位 191–160。仍需核对生产指令、标签复用、执行结果及其存活时序。

[MemStep.equivalent](HumaDutMemStep.v) 从同一条 ROB 指令计算 load、store 的分类与位宽。SB、SH、SW 的数据条件分别比较掩码 0xff、0xffff、0xffffffff 下的 STQ 历史值与本槽 rs2。rs2 来自指令位 24–20 选定的寄存器，x0 恒为零。与原契约等价需要合法轨迹、有效槽、仲裁一致、指令匹配和无陷阱。

[MemAlign.translated_low](HumaDutMemAlign.v) 证明参考数据翻译未报错时保留 12 位页内偏移，覆盖直通、4 KiB 和 4 MiB 页。[StoreLanes.physical](HumaDutStoreLanes.v) 从正常访存的异常逻辑推出字和半字的物理地址对齐。[StoreLanes.on_trace](HumaDutStoreLanes.v) 在正常 store 的 MemStep 契约下，将四位字节选通和对齐后读回值正确归约到 STQ 功能码低两位不等于 3。定理采用 [HumaStore](HumaStore.v) 的 RV32 函数描述，STQ 三个字段来自整机生成电路。它没有把该条件加到 Checker 的 71 项断言中，也不证明缓存最终写入。

[TrapEffects.on_trace](HumaDutTrapEffects.v) 单独验证陷阱时的 17–23 和 67–70。它只要求合法轨迹、两侧仲裁一致、发生陷阱，以及在无中断且首槽不含 ROB 故障或 ECALL 时，若是 EBREAK 则禁写或目的为零。[Interrupt.on_trace](HumaDutInterrupt.v) 仅凭合法轨迹和两侧均接受中断即可验证 store 与写回的八项断言。

[HumaDutPriority.v](HumaDutPriority.v) 的 `Priority.on_trace` 覆盖 18、21–61 和 67–70。第 0 拍直接由复位处理。后续只在上述 ROB 事件上需要契约。[HumaDutCommit.v](HumaDutCommit.v) 的 `Commit.step` 将后续拍范围扩展至 17–61 和 67–70，且从更早的目的寄存器字段和取指历史出发。[HumaDutEffects.v](HumaDutEffects.v) 进一步从真实译码与源寄存器推导 store 参考侧，并将 trap 与 interrupt 追到上一拍的 89897 和 58447。这些定理直接使用整机生成电路，无需另给模块化 checker 样本、比较器等价或报告使能对齐。剩余条件如下。

| 编号 | 已核对的物理路径 | 仍需从处理器历史证明 |
| --- | --- | --- |
| 0–1、62–66 | [原始指令](HumaDutFetchLine.v) 取自上一拍 447 位 FTQ 行的 256 位数据和 ROB 位 78–76。[两个半字](HumaDutParcels.v) 与 [读地址及数据](HumaDutReadTrace.v) 使用同一个 32 位取指字。[x0](HumaDutRead.v) 的 62、64 仅需合法轨迹 | 半字检查或参考接受取指时，上一拍 ROB 指令与 FTQ 选择的字相等 |
| 2–11 | [四个页表读口和取指物理地址](HumaDutWalkTrace.v) 使用八槽选择并还原真实请求使能 | 无中断且有请求时对应 PTE 历史存在且地址相等，[FTQ 位 394](HumaDutFetchValid.v) 反映的取指故障和成功时的 PA 与参考一致 |
| 12–16 | [屏障](HumaDutFence.v) 核对 order 掩码、FENCE.I 和 SFENCE.VMA。后者用全范围刷新覆盖两条作用域断言 | 有效取指时，三类屏障的 ROB 分类与异常条件符合 FenceFetch.alignment |
| 67–70 | [ROB 写掩码](HumaDutRobMask.v) 核对目的寄存器、异常和中断门控，PRF 按 ROB 位 101–95 选择。已证明[参考写回选择](HumaDutResultPath.v)及 [x1–x31 后态](HumaDutRefBank.v)，无需假定后态一致 | 可选 [FTQ 译码和执行结果](HumaDutGprData.v) 或 ROB 路径。前者只需有效目的编号一致及非零写时历史值与译码值一致。后者在同步异常下还需 EBREAK 禁写或目的为零 |
| 18、21–23 | [存储队列](HumaDutStqProtocol.v) 按槽读取 qid 并[回放实际写历史](HumaDutStqHistory.v)。[参考 rs2](HumaDutRs2.v) 来自本槽前的架构状态。[比较器](HumaDutStoreBus.v) 按 8、16、32 位掩码比较 | 无陷阱时 [ROB 分类](HumaDutSqNormal.v) 与指令相符，首槽 store 未置 flush_pipe，前缀 store 顺序占有队列且已写回，未被禁止或 SC 失败，回放的 PA、位宽与 rs2 有效低位正确 |
| 24 | [nextpc](HumaDutSeqTotal.v) 还原异常重定向、冲刷、控制流和顺序路径。无陷阱时已从 FTQ 指令和比较器推导 JAL、JALR 和六种分支的跳转判决 | [重定向](HumaDutRedirectStep.v) 使用第 27 项的路由条件。向量中断需核对原因码，非直接模式的同步异常仍需核对目标。普通控制流目标和非陷阱冲刷目标正确，顺序执行时无跳转且无压缩指令 |
| 25–61 | [CSR](HumaDutTransactions.v) 核对写授权、七个字段的写入及保持路径、事件编码、别名、末槽选择及[未实现地址的写效果](HumaDutCsrExact.v)。允许没有写效果的读取 | [中断存在条件](HumaDutIrqWinner.v) 及无中断时的同步异常一致，未实现地址命中时写效果为零，[特权级](HumaDutModePolicy.v) 的委托方向与返回指令分类一致，其他动态字段的更新或保持正确，末槽写 MISA 或 MHARTID 时保持旧值 |
| 17、19、20 | [load](HumaDutLdStep.v) 从 ROB 类型和陷阱位计算使能，按取指字译码位宽并检查地址拼接 | 无陷阱时 ROB 类型 5 对应 load，load 响应的物理地址与位宽正确 |

[HumaEmbed.v](HumaEmbed.v) 还保留了模块化 `priority_trace` 路径。其 `identity_ports` 直接证明 29–31，综合后这三个标识 CSR 都在比较两个零。尚未从 [DutTrace.legal](HumaDutTrace.v) 推出全部契约，[DutExistence.canonical](HumaDutExistence.v) 已给出满足初态和输入条件时的合法轨迹。内核复检通过只说明已写定理按其前提成立。

### 整机的 146 项断言

[Safety.split_ports](HumaDutSafety.v) 在合法轨迹上证明，整机 `DutTrace.safe` 等价于 71 项 checker 断言成立且剩余 58 项适配器诊断成立。另有 17 项诊断已直接从合法轨迹推出，分别是 [冲刷掩码](HumaDutFlushValid.v) 和八槽 [load、store 的 ROB 有效位](HumaDutMemoryValid.v)。`Safety.on_trace` 在 `Upstream.contract` 下进一步将整机安全性化为剩余诊断。`pending_spec` 和 `count` 核对编号与数量。编号从零开始。

| 整机编号 | 待证诊断 | 项数 |
| --- | --- | --- |
| 71、73–79 | 跨拍 PC 连续、同拍前槽有效与 PC 连续 | 8 |
| 80–111 | FTQ 有效字、虚拟地址、行地址与页故障位 | 32 |
| 112–113 | GPR 状态一致、CSR 陷阱与提交异常一致 | 2 |
| 115–145 的奇数项 | load 和 store 队列就绪及标识对应 | 16 |

[Refinement.diagnostics](HumaDutRefinement.v) 已将所有 58 项按原使能条件改写。80–111 由 [FTQ 记录](HumaDutMatchDiagAll.v) 的有效位、PC、行内偏移与故障位刻画。115–145 的奇数项由 [16 项队列条件](HumaDutMemReadyAll.v) 刻画。[71](HumaDutContLast.v) 追到复位后上一次有效提交的最后一个槽的 nextPC，允许中间任意多拍为空。[73–79](HumaDutContAdjacent.v) 的前槽有效由提交前缀保证。同一 FTQ 项、来源为一次实际前端传输且按顺序执行时，PC 连续等价于行内位置恰好递增 1。不同项仍比较重建的取指地址，控制转移仍需对应到目标。112 已排除 x0 和复位，检查[实际上一拍 RAT 映射与 PRF 写入冲突](HumaDutStateNextCondition.v)。113 用[特权状态回放](HumaDutTrapNextReplay.v) 表示 xRET 和 ECALL 的差异。此处为基础等价改写。上方的 RV32IM 顶层入口已消去其中 33 项。

[Retirement.safety](HumaDutRetirement.v) 在 `Retirement.aligned` 下进一步将上述 58 项拆为其余 57 项诊断和 113 的[精确差异条件](HumaCsr.md)。尚未证明无条件的 `DutTrace.all_assertions`。

## 需保留的反例和限制

- `python3.11 scripts/huma_pc_sat.py` 对照六种条件分支、JAL、JALR。Bare M 态、无中断且无 C 扩展时，四字节对齐目标可直接比较。跳转到低两位为 10 的目标时，例如对齐 PC 上的 `0x0020006f`，BRU 给出 PC+2，参考要求原因 0，mtval 为目标。同一检查接入 ROB 异常控制器后确认，无页故障、非法指令或中断时不会补报。[PipelineAlignment.fails25](HumaDutPipelineAlignment.v) 在首槽有效退休且实际参考对齐故障位非零时，直接证明 #25 失败。复位到该事件的可达性以及由目标偏移推导该故障位仍待证明。
- `python3.11 scripts/huma_npc_reserved_sat.py` 对锁定的 RV32 IDU 和 RiscvTrans 进行组合 SAT 检查。Bare、PC 为 `0x80001000`、无中断和取指异常、U/S/M 三种模式下，BRANCH 的 funct3 为 2 或 3，或 JALR 的 funct3 非零时，IDU 仍输出控制流类型且 illegal_inst 为零，参考模型触发异常。M 模式下 mcause 为 2。脚本另检查 `0x00001067`、`0x00002063`、`0x00003063`。该结果只涉及组合译码，整机是否可到达相应退休事件尚未证明。
- RV32 的 `lsu_pkg.mem_width` 对功能码低两位 2 和 3 都报告四字节，`store_strb` 和 `align_store_data` 对 3 返回零。单看位宽不能排除这种编码。StoreSAT 的 `sq_func` 与指令字段独立，`cover_alias` 检查对齐 SW 配合队列功能码 3 的孤立输入，`lanes_ok` 检查宽度一致时的选通及读回条件。该输入是否可由真实分派和地址通路产生仍需证明。
- `scripts/huma_store_test.sh` 在普通 ROB 提交输入下覆盖 SB、SH、SW 各四种偏移。SH 偏移 1、3 和 SW 偏移 1、2、3 时 LSU 接受，参考报原因 6，mtval 等于有效地址。该测试直接驱动提交输入，不能据此断言整机可达。`python3.11 scripts/huma_store_sat.py` 中数据比较限定自然对齐，记录位宽、低位掩码与总线字节选通的区别。
- [CSR 记录](HumaCsr.md) 列出 IRQ 优先级、委托、SEIP、xRET、WARL 与缺失 CSR 的补零处理。[屏障记录](HumaFence.md) 包含保留编码、U 态和 TVM 差异。[PTW 记录](../verification/ptw/README.md) 包含非叶 U/A/D 与高 PPN 截断差异。切换 SATP 后命中的旧翻译还需单独约束页表历史。

整机生成模型没有添加 assume 端口。局部比较的适用范围写在各定理前提和 SAT 查询中。没有将所有未证部分统一假定为正确。

## 2026-12-26 复检记录

Rocq 9.0.1 下执行 `HUMA_INCREMENTAL=1 JOBS=72 scripts/huma_prove.sh validate` 成功。内核复核包含未变更依赖的缓存结果，覆盖 5116 个项目模块，连同依赖共 5341 个库。`Print Assumptions ProofScope.execution` 仅列出 10 项 PrimInt63 和 PrimString 原语。构建结束时已比对工作区源码，5118 项输入的 SHA-256 均通过检查。此次 `build/rocq9/check/full.validate.sha256` 的 SHA-256 为 `4abc15f93a67f943d253bb2eea4637d1884c8d59bc713b9d925c3f1daeb3bff9`。

独立重生成的整机电路、JSON、源清单、模块化 checker、GPR 和 PTW 的 Rocq 文件与交付版本一致。PTW 对齐循环改写通过 SAT 等价检查。上述复检不消除顶层定理的三个前提或前端信任边界。
