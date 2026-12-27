# RV32 差异登记与局部排除

对象为 RV32 `b5a3b527`、nut-proof `387e40a7` 和仓库的 Sv32 补丁。编号从零开始。这里按触发原因归类，同一原因可以影响多个输出。仿真直接驱动子模块或 SAT 放开寄存器时，见证只说明局部行为。整机定理中的反向蕴含也不保证存在从复位开始到达前提的指令流。

## 联合定理的精确排除

[ProofScope.all_checks](HumaDutProofScope.v) 的排除条件为逐拍 `~mismatch`。其中 `mismatch = reproduced ∨ prf_mismatch`。下表列出所有直接分支，时间、使能、位宽和写回条件以链接的定义为准。没有添加 RTL assume 端口。

| 谓词 | 触发范围及证据入口 |
|---|---|
| `event_error` | [event_gap](HumaDutProofScope.v) 包含中断路由与向量、跳转目标、系统指令权限、访存对齐、保留编码、LR.W 和分支奇地址。 |
| `prior_error` 与 `line_conflict` | [跨拍](HumaDutPipelineCrossLine.v)与[相邻槽](HumaDutPipelineAdjacentContinuity.v)截断、[ROB 与 CSR 陷阱不一致](HumaDutPipelineTrapTop.v)、xRET 和中断优先级。 |
| `load_error` | [缓存异值返回](HumaDutPipelineLoadSplit.v)与[模拟设备的窄读扩展](HumaDutPipelineLoadHeldMmGap.v)，仅对相关 Load 取样。 |
| `bank_error` | 普通退休时的 [CSR 引脚、写入及读值](HumaDutPipelineCsrPinGap.v)，含外部中断位的采样和历史写命令。 |
| `sync_error` | [同步陷阱](HumaDutPipelineSyncGap.v)的路由、非法指令原因与陷阱值差异。 |
| `translation_error` | [取指](HumaDutPipelineFetchGap.v)和[数据](HumaDutPipelineDataGap.v)的 PTE 支持范围、根表差异、M 模式委派、页故障指令编码与对齐、[页故障时的读值冲突](#页故障时的读值冲突)。 |
| `prf_mismatch` | [延迟完成期间的实际异值读取](#ldq-延迟完成时的-prf-中间值)。仅该分支仍可能覆盖最终断言全部通过的轨迹，故保留不使用这一排除的 `joint_remaining`。 |

`reproduced` 是前六行的并集。对合法、满足 RV32IM 范围的轨迹，`joint_remaining` 的正向蕴含证明安全前缀内不会出现这些事件。它不证明每个事件从复位可达。

[ProofScope.joint_remaining](HumaDutProofScope.v) 把每拍安全等价分为没有 reproduced 事件和 remaining_checks。except_reproduced 在显式排除以下事件后保留其余全部检查。

- ROB-ECALL、ROB-RET 按 PipelineTrapTop.conflict 逐拍检查，包括复位、冲刷和无中断门控。模块测试 2048 组载荷，命中 136 组。
- IRQ-ROUTE、IRQ-TIE 仅在选中退休时检查。存在机器级候选时只排除 MEI 与 MSI 或 MTI 同时有效。否则仅排除达到 M 态响应条件的未委托 S 类请求，或 SEI 无效时 SSI 和 STI 同时有效。模块测试 16384 组，参考单方响应 592 组、方向不同 444 组、同方向原因不同 5400 组。两类模块测试均不证明整机可达。中断向量、PC 对齐和 SEIP 由下文 IRQ-EDGE 精确分离。
- SEQ-LINE 分离跨拍 #71 和相邻退休槽 #73–79 的精确截断条件。
- LDQ-RETRY 与 LDQ-WRAP 只在普通 Load 选中退休、地址一致、非零 rd、最后写回命中缓存、真实异代或回绕且低优先级参与口在所读片段额外置位时分离。见 [PipelineLoadSplit.gap](HumaDutPipelineLoadSplit.v)。模块级复现未证明整机可达，消费该结果的后续指令仍需单独验证。
- CSR-STALE 仅分离选中、无陷阱、纯读且残留写命令实际改变可写位的情况，外部 SEIP 及读写位差异由 bank_gap 的其他分支逐项检查。
- RET 仅按 return_gap 排除正常退休的 EPC 对齐或 MPRV 差异。下文提供完整 SoC 复现。

## 退休入口的排除范围

[ProofScope.exclusions](HumaDutProofScope.v) 在 Rocq 定理中显式传递。没有修改 DUT 或 checker 的使能，没有加入全局公理。[直接路径](HumaDutPipelineRetirement.v) 和 [带翻译记录的普通退休路径](HumaDutPipelineTranslated.v) 共用差异判据。仅对 `selected` 实际选中的退休事件生效。

- 中断拍的 [irq_gap](HumaDutPipelineTrapTop.v) 已在顶层等价改写为[退休前判据](HumaDutPipelineEventBefore.v)的否定，逐项检查中断方向及优先级、所选向量低位 10/11、FTQ PC 奇地址和 SEIP 注入差异。该谓词在 taken 的活动拍与完整 checker 失败等价，各子情形的整机可达性单独判断。
- 普通退休 SEIP 仅在本槽为最后一槽、引脚 6 有效、引脚 5 与提交前 235487 的第 9 位不同才触发。[分支对齐判据](HumaDutPipelineBranchBefore.v) 已将 215646 还原为实际跳转与退休前 MISA.C 所规定的目标对齐条件，Load/Store 仅对实际宽度检查虚拟地址对齐。中断和普通退休的 SEIP 条件不同。
- LDQ-RETRY 只排除选中非 IRQ 且依赖寄存器输入的指令之前出现的异代次混合异值事件。必须满足同一槽已发出、状态 9、实际扩展后的值不同、冲刷再分配及旧新两路返回的历史，且返回拍 p 满足 p+3 ≤ j，其中 j 为退休采样前一拍。相同数据、单独的重试、仅仅发生冲刷都不触发。整数写 x0、无相关非零源、同源条件分支、JAL 等由 `independent` 排除在该历史限制之外。[PipelineConsumer.stale](HumaDutPipelineConsumer.v) 还要求命中当前消费者的实际源、唤醒脉冲、标签和写回所有者，且 ROB 索引对应异值事件的 LDQ 槽。只有历史异值而无该关联时，不触发排除。关联成立仍不保证最终输出不同。
- 同代次回绕在 `ProofScope.run` 中作为 `open_cycle` 返回，在 `ProofScope.safety` 中保留当前消费者可能受影响端口的证明义务。没有假设缓存公平、限制填充时长或排除所有重复写回。局部 RTL 复现和整机可达性分开记录。

## 已有精确判据

[KnownMismatch](HumaDutKnownMismatch.v) 把排除写在需要它的定理入口，调用者可在对应情形使用触发条件的否定。没有修改生成网表、断言使能或全局轨迹定义。每个定理仍需其签名列出的合法轨迹、报告事件和路径条件。缺少路径证明时，结论仍然是条件性的。

| 编号 | 触发和影响 | 局部排除及证据 |
|---|---|---|
| SEIP | 普通退休时，最后一个退休槽且外部 SEIP 有效，注入值不同于此前按历史命令确定的位。旧核外设写覆盖软件状态，影响 #37、#51 | `ordinary` 只对这两项要求 `~seip`。在支持的 Bare 路径上 `bare` 证明全部 71 项与该条件等价。其余编号不要求 SEIP 不变 |
| MIP/SIP 历史写影响 | 当前 fetch 未更新 MIP/SIP 时，最后一个退休槽仍可能受历史命令影响。检查位 1、5 的实际变化，以及未注入时位 9 的实际变化。仅有历史写命令不足以判定失败 | [SeipReason.local_case](HumaDutPipelineSeipReason.v) 给出 #37、#51 各自等价于排除 `incident` 和 `extra`。若分派指令也未更新两者，`victim` 进一步追溯到先前的 MIP 写或被委托的 SIP 位 1 写。任意 CSR 命令用 [SeipFull.exact](HumaDutPipelineSeipFull.v) 比较三位操作结果。这里记录条件，未断言每种组合均可达 |
| ROB-ECALL | 复位解除、冲刷、无中断，首槽 ECALL 且特权编码为 2，ROB 报陷阱，CSR 不报 | 与下一行共用 `diagnostic`，#113 当且仅当 `~trap`。特权编码为 2 的其他轨迹仍在范围内。编码来自 [返回历史](HumaDutTrapNextReplay.v) |
| ROB-RET | 同样的复位、冲刷及中断条件下，首槽 MRET/SRET 同时带取指、加载、存储页故障之一或非法位。ROB 报异常，CSR 优先处理返回 | `scripts/huma_trap_test.sh` 枚举 2048 组 ROB 载荷，上两类分别 16 和 120 组 |
| M-DELEG | 双方仲裁一致且 ROB/CSR 一致的 M 态同步异常，节点 89888 在 {16,32,64,128} 中，且 MEDELEG 对应原因位为 1。旧核转 S，参考留 M | `machine_iff` 给出 #27 与 `~machine` 的等价关系。[顶层路由](HumaDutPipelineTrapRouting.v) 仅在 M 态约束实际采用的原因位。M 态 ECALL 的独立差异见 ECALL-TVAL |
| IRQ-ROUTE | 有可在 M 态处理的未委托 S 类请求但没有 M 类请求，旧核可能漏报或送 S | `irq_presence` 只比较有无，允许 S 全局使能或 `routing`。接受中断时方向一致等价于 `routing`，见 [route_iff](HumaDutTrapNextAdmits.v) |
| IRQ-TIE | 有 M 候选时 MEI 与 MSI/MTI 同时有效，或无 M 候选、无 SEI 且 SSI/STI 同时有效。例 MTI+MEI 为 7 对 11 | 接受中断时 `irq_code` 仅对方向和原因共同要求 `routing /\ no_tie`，不禁用全部并发。向量目标还取决于所选原因。见 [16384 组局部测试](HumaCsr.md) 和 `scripts/huma_irq_test.sh` |
| FENCE-PRIV | 有效报告、无中断、取指接受，SFENCE.VMA 位于 U 或 S 且 TVM=1，ROB 类型 12 并且异常位为空。参考报非法，DUT 无同步异常 | `fence` 证明 `denied` 必然打破仲裁一致性。排除此项只消除这一类失败，其他陷阱的仲裁仍需证明。例 0x12000073。[顶层判据](HumaDutPipelineSfence.v) 已包含权限检查。 |
| ST-ALIGN（含 SH-3） | SH 有效地址模 4 为 1 或 3，SW 为 1、2 或 3。普通 ROB 提交输入下 LSU 接受，参考报原因 6，mtval 为有效地址 | [直通判据](HumaDutPipelineStoreFault.v) 在有效普通退休、仲裁、直通和合法 Store 条件下证明 #25 等价于自然对齐，不依赖 Store 数据来源。[仿真](../verification/tests/huma_store_tb.sv) 直接驱动提交端，整核可达性待证 |
| PC-ALIGN | 首槽 0 被选中并满足退休事件，ROB 类型为 1、2 或 4，无页故障、非法指令和中断，参考目标对齐故障节点 215646 非零 | [PipelineAlignment.fails25](HumaDutPipelineAlignment.v) 证明该条件必使 #25 失败。只对这个范围使用 `~PipelineAlignment.excluded env s j`。未证明从复位可达。例为未启用 C 时在四字节对齐 PC 执行 0x0020006f，详见[筛选记录](INVARIANTS.md) |
| CSR-ABSENT | PMP、counteren 等缺失寄存器接零，参考产生非零更新时无法对应 | [CsrExact.exact_bank](HumaDutCsrExact.v) 对活动报告给出充要条件，仅在命中该缺失地址时要求写效果为零，允许读及无效果的写 |

在满足普通退休的 common 条件时，[SeipFailure.both](HumaDutPipelineSeipFailure.v) 分别证明 #37、#51 通过当且仅当没有 incident。该事件要求当前为最后退休槽、外部注入引脚 6 有效，且历史上最后一次决定该位的值与引脚 5 相反。[SeipOrigin.unique](HumaDutPipelineSeipOrigin.v) 证明该历史来源唯一，按复位、外部采样、有效的 mip 软件写入顺序判定。[SeipDelta.ordinary](HumaDutPipelineSeipDelta.v) 对 DUT 的 bank37 和参考端口 100545 逐字异或，差异只可能为 0 或 0x200。该结论不扩展到任意 CSR 指令。

## 局部复现、位差异和平台边界

| 编号 | DUT 与参考差异 | 处理范围和证据 |
|---|---|---|
| PC-RES | BRANCH funct3 为 2/3，或 JALR funct3 非零，IDU 仍按控制流执行，参考报非法 | `scripts/huma_npc_reserved_sat.py`，见 0x2063、0x3063、0x1067。仅组合译码证据 |
| FENCE-RES | 0x0000200f，IDU 当作普通 FENCE，参考 M 态原因 2 | [屏障记录](HumaFence.md) 和 `scripts/huma_fence_sat.py`。未外推至所有屏障 |
| SQ-FUNC | 独立输入下 SW 配队列功能码低两位 3，宽度仍为 4 字节，但选通和数据为零 | `scripts/huma_store_sat.py` 的 `cover_alias`。队列功能码来源是待证不变量，不能假设为正确或将此组合作全局排除 |
| CSR-BUF | 写缓冲已有有效写，CSR 提交被中断抢占，未 drop、未覆盖，后续只读指令获许可时写出旧请求。MSCRATCH=0x13579bdf 或读 MCAUSE 时 MXR 从 0 变 1 | `scripts/huma_trap_test.sh`。[只读退休判据](HumaDutPipelineZicsrReadOnly.v) 已纳入重放，检查遗留写命中的寄存器及其有效变化位。[history 和 fire](HumaDutPipelineZicsrStale.v) 在只读路径条件下刻画旧写请求重放。页故障属于 [stale 的必要条件分析](HumaDutCsrPathProgress.v)，不能由局部中断见证推断其可达 |
| CSR-PENDING | CSRRC mip、源 0x220、外设 SEIP 注入 1 可覆盖软件清位。机器侧挂起位也可由软件写 | `scripts/huma_csr_sat.py` 仅在注入有效时核对合并后的位。机器位投影为下一步中断线，外设来源仍待核对 |
| CSR-WARL | MSTATUS/SSTATUS、MEDELEG、MTVEC 的掩码或保留位处理不同。MISA 可写，参考保持。MHARTID 在旧核有全写掩码，参考只读 | [MSTATUS/SSTATUS](HumaDutPipelineStatusDelta.v) 的差异范围分别为 0x8001e851 和 0x80018811，含 MPP 修正和 SD 重算。[MEDELEG](HumaDutPipelineZicsrDelegate.v) 保留位掩码为 0xffff4400，[MTVEC](HumaDutPipelineZicsrVector.v) 保留 bit 1。[读写掩码](HumaCsr.md) 和 `scripts/huma_csr_sat.py` 中的 `warl` 是局部条件。[MISA 写入](HumaDutPipelineZicsrMachine.v) 在 misa 的范围内仅比较写结果与原值。[MHARTID 写入](HumaDutPipelineZicsrRetire.v) 若无陷阱退休则检查必失败。下文的整机测试 `read_wide_f14` 已复现，写入前先有 MISA 的 #28 |
| EPC | 普通写口的 MEPC 低两位与旧值、SEPC 最低位与零可能不符。读口对 SEPC 位 1 的处理还取决于 72518 | [CsrNormalMasked.exact](HumaDutCsrNormalMasked.v) 和 [读值记录](HumaCsr.md)。仅检查读出或写入所涉及的差异位 |
| RET | 旧核 xRET 保留 MPRV 且用原 EPC，参考可能清 MPRV、裁剪 EPC | 无陷阱且仲裁一致时，[#24](HumaDutPipelineReturnNext.v) 失败当且仅当所选 EPC 未按 misa.C 对齐（C=0 时 4 字节，否则 2 字节）。[#33、#49](HumaDutPipelineReturnStatus.v) 的差异条件为旧 MPRV=1 且执行 SRET 或 MRET 的 MPP≠3。已从复位进行 [SoC 仿真](../scripts/huma_return_soc.sh)，见下文。两项判据均保留在 joint 结论。 |
| TVEC | 同步异常在特权方向一致且独立诊断 #113 通过时，所选 xTVEC 低位 01、10、11 均会导致目标地址失配。中断方向与 cause 一致时，10、11 失配 | [同步入口](HumaDutPipelineTrapTarget.v) 与 [中断目标](HumaDutPipelineIrqTarget.v) 分开判定，保留中断向量模式 01 |
| ECALL-TVAL | M 态 ECALL 的原因 11 受 MEDELEG[8] 影响。非法指令与 breakpoint 的 tval 策略不同 | [CSR 记录](HumaCsr.md)。[同步 M 态 ECALL 且 MEDELEG[8]=1](HumaDutPipelineEcallExclude.v) 的 DUT 原因降为零，参考无法同时满足仲裁与原因一致。断点要求 PC=0，非法指令按 [TVAL 判据](HumaDutPipelineTrapSimple.v) 检查。未引入可达性假设 |
| VM-PTR | 顶层 0x11 为非叶 U=1，DUT 仍下钻，A/D 也未检查 | [PTW 见证](../verification/ptw/README.md)。只对实际下钻的指针检查 U/A/D，叶项不受此限制 |
| VM-PPN | 底层 0x40000043 的 PPN=0x100000，32 位物理接口输出 0 | [PTW 见证](../verification/ptw/README.md)。保留截断行为证明，完整页号比较只约束使用的地址。取指侧 [representable](HumaDutPtwNextRefRecords.v) 仅在翻译有效时要求支持 |

[PipelineSv32Store.translated](HumaDutPipelineSv32Store.v) 和 [PipelineFetchReport.translated](HumaDutPipelineFetchReport.v) 在启用翻译且模式匹配时给出许可的充要条件。只对所需且判定成功的路径检查 supported，未用全局 PTE 限制替代请求与响应标签一致性。

[Sv32 组合比较](INVARIANTS.md) 给出 VM-PTR 和 VM-PPN 改变 Store 写使能的交集条件。若另一路也拒绝访问或地址不对齐，不能仅凭 PTE 差异断言组合许可产生的写使能不符。未对齐退休事件的 DUT 写引脚由 [PipelineStoreMasks.enable](HumaDutPipelineStoreMasks.v) 单独判定。页表读请求本身仍可能不同。

## RET 从复位到 xRET 的 SoC 复现

运行 `scripts/huma_return_soc.sh`。脚本在固定 RV32 快照上用 Verilator 5.028 开启 `--assert`，连接原始 [CheckerWithAction](../verification/reference/CheckerWithAction.sv)。为兼容 Verilator，脚本只把 IDU 常量表的键名展开为已声明的数值。[测试台](../verification/tests/HumaReturnSoc.sv) 复位五拍，通过 DDR 从地址 0 提供下列指令字，其余位置填 NOP，外部中断注入关闭。脚本允许断言报告后继续仿真，逐案核对实际退休指令和全部报错编号。日志保存在 `build/huma-return-soc/`。

下表默认始终选择第 0 槽，数值为十六进制。所有返回均从 M 到 U，无中断或同步异常，MISA 为 `40141103`。

| 指令字（按执行顺序） | 观测到的 DUT / 参考值 | 失败断言（按报告顺序） |
|---|---|---|
| `14125073 10200073` | SEPC 写 4 后 SRET，NPC 为 4 / 4 | 无 |
| `14115073 10200073` | 第 28 拍 SEPC 均为 2，第 55 拍 SRET 的 NPC 为 2 / 0 | #24 |
| `34115073 30200073` | 写 MEPC 时为 2 / 0，MRET 的 NPC 为 2 / 0 | #39、#24 |
| `1410d073 10200073` | 写 SEPC 时为 1 / 0，SRET 的 NPC 为 1 / 0 | #47、#24 |
| `3410d073 30200073` | 写 MEPC 时为 1 / 0，MRET 的 NPC 为 1 / 0 | #39、#24 |
| `000200b7 30009073 30200073` | 第 46 拍 MSTATUS 均为 20000，第 73 拍 MRET 后为 20080 / 80 | #33、#49 |
| `000200b7 30009073 10200073` | 第 46 拍 MSTATUS 均为 20000，第 73 拍 SRET 后为 20020 / 20 | #33、#49 |

#33 和 #49 使用同一个有效条件和同一对 MSTATUS 信号，见生成代码第 [11499](../verification/reference/CheckerWithAction.sv#L11499) 和 [11563](../verification/reference/CheckerWithAction.sv#L11563) 行。两个编号均反映 MPRV 位差异。

对上表中先触发 #39 或 #47 的三例，另测 `+slot1_prefix`。前 40 拍选择第 1 槽，随后选择第 0 槽。写 EPC 时 ROB 有效掩码为 `01`，因此第 1 槽没有报告。三例均仅在 xRET 报 #24。选槽只影响观察器，不影响 DUT。由此可见，同一选槽轨迹上较早各拍未报错，不能保证每次历史 EPC 写都通过了比较。固定第 0 槽时，SEPC 写 2 及两个 MPRV 例也均在 xRET 首次报错。这里给出的是 RTL 仿真证据，Rocq 中仍保留原有的条件等价定理。

## MMIO-ENV 模拟设备窄读的扩展格式

运行 [整机测试](../scripts/huma_mmio_soc.sh)。[测试台](../verification/tests/HumaMmioSoc.sv) 从复位启动 RV32 SoC，返回两条指令 `100000b7`（`lui x1,0x10000`）和 `00008103`（`lb x2,0(x1)`），后续填 NOP。只驱动顶层引脚。置 `env_modeled=1`、`env_rdata=0x00000080`，第 46 拍观察到一次 `env_rd_en=1`，地址 `0x10000000`，`env_rd_func3=0`。第 50 拍检查器收到 PC 4 的无异常、无中断提交，读宽度 8，读数据 `0x00000080`。DUT 写回 x2 的值仍是 `0x00000080`，参考结果为 `0xffffff80`，原始 CheckerWithAction 仅 #69、#70 失败。

在 RV32 快照的 `rtl/memsys/peripheral_axi/peripheral_axi_ctl.sv` 中，`local_serve` 的读分支直接锁存 `env_rdata`，AXI 应答分支才使用 `fmt_rdata_ext`。因此模拟设备若只给出原始低位，DUT 与参考可能不一致。当前合法轨迹对输入 10 只检查 32 位类型。若外部设备已按请求正确扩展，则该组差异消失。下表列出每种读指令在非零目的寄存器下要求的完整返回值范围，按无符号数解释，含两端。

| 读指令 | 相符范围（十六进制） | 已复现的差异输入 |
| --- | --- | --- |
| LB | 00000000–0000007f 或 ffffff80–ffffffff | 00000080、ffffff7f |
| LH | 00000000–00007fff 或 ffff8000–ffffffff | 00008000、ffff7fff |
| LBU | 00000000–000000ff | 00000100 |
| LHU | 00000000–0000ffff | 00010000 |
| LW | 00000000–ffffffff | 无 |

[回归脚本](../scripts/huma_mmio_soc.py) 在 14 组整机运行中核对真实请求、提交及断言编号。上述 6 组仅触发 #69、#70，其余 8 组通过，含同一 LB 读到 0x80 且 rd=x0 的对照。日志位于 `build/huma-mmio-soc/`。

[split_fields](HumaDutPipelineLoadHeldMmGap.v) 将模拟设备差异和剩余 AXI 检查分离。在选中普通 Load 退休、rd 非零时，沿 ROB 最后一次写回找到直接或暂存的设备返回拍 t。只有 t−2 拍模拟设备被选中、实际发起读，且输入 10 不等于按提交指令扩展的结果时才命中 `gap`。这个偏移相对于设备返回拍，退休可能更晚。[failed](HumaDutPipelineLoadHeldMmFault.v) 证明在合法轨迹、RV32IM、选中退休、无陷阱和 Load 解码条件下，命中时整拍检查无法通过。`data69` 在中断仲裁和地址一致时进一步给出 #69 的充要条件，同时保留缓存冲突及 AXI 条件。

## LDQ-RETRY 冲刷后旧命中与新命中同时写回

[retry_gap](HumaDutPipelineLoadPortReport.v) 精确标出优先口未被转发占用、低编号实际参与口代次过旧且在本次读取片段内额外置位的情况。该条件的否定仍是联合等价判据的一部分。模块级复现不能说明整机可达。已证明状态 9 的缓存优先口不会被转发占用。同代次回绕仍按实际额外置位判定。

[PipelineImpact.affected](HumaDutPipelineImpact.v) 将关联的异代次混合事件和同代次回绕分开。回绕仍在证明范围内。[顶层消费者条件](HumaDutPipelineFiltered.v) 已由 `ProofScope.local_outputs` 按各操作数的冲突见证分别检查，无需额外判定全局关联事件。已证明独立指令满足消费者条件，Load 自身的数据来源仍需验证。`first` 证明 j < 20 时两者均不可能，`early` 证明 j ≤ 54 时只需考虑异代次事件。[Load #19](HumaDutPipelineLoadLocal.v) 还要求地址操作数确有冲突见证。[联合验证 #19 与 #69](HumaDutPipelineLoadDeliveryExact.v) 时，地址一致即可复用普通缓存数据路径，异值双写仍核对合并值。[单独验证 #69](HumaDutPipelineLoadFinalSample.v) 时没有地址一致前提。

设备响应的局部差异示例为 LBU、队列地址偏移 1、有效地址偏移 0、返回值 1。DUT 写入 1，移位后提取的低字节为 0。偏移相同也可能因扩展不符产生差异，例如 LB 返回 0x00000080，符号扩展为 0xffffff80。[Rocq 等价证明](HumaDutPipelineDeviceOffsets.v) 和 [Z3 脚本](../scripts/huma_device_offsets.py) 仅判定数据通路。在正常 Load 的仲裁前提下，若 #19 成立，[PipelineLoadPaActual.offset](HumaDutPipelineLoadPaActual.v) 已排除偏移不同的情况。单独检查 #69 仍保留偏移判据。偏移相同但扩展不符的整机可达性仍待证明。两者均未作为 assume。

[四组 RTL 对照](INVARIANTS.md#冲刷后重试的四组对照) 在真实加载流水线和数据缓存上复现了同一 ROB、同一非零物理寄存器同时写入异值。早回 AXI 写响应时只有新值。尚未证明整核从复位可达或导致退休错误。

### LDQ 延迟完成时的 PRF 中间值

运行 [重试测试](../scripts/huma_retry_test.sh) 的 `+defer` 组。测试台在新 Load 前分配一条地址未决的 Store，LDQ 5 的 Load 可投机越过它。延迟 AXI 写响应时，ROB 6 的 Load 首次写回同时驱动两个有效端口，物理目标均为 7，数据分别为 `0x80000400` 和 `0x80000040`，两端口均推迟完成。接入 `prf_wb_pipe`、`prf_write_arb` 和 `prf_regfile` 后，异步读口可读到 `0x80000440`。保持四拍无写回，再把旧 Store 地址解析为不重叠的 `0x80000100`，同一 Load 二次写回 `0x80000040`，无延迟或冲刷请求，寄存器读口随后变成 `0x80000040`。提前 AXI 写响应时两次读口值均为 `0x80000040`。异代次和四位代次回绕分别在首口 TLB miss 与 MMIO 激励下检查。

[PipelineRecentPair.needed](HumaDutPipelineRecentPair.v) 证明实际源值变化见证要求两次相邻的非空物理写回。两次写回之间同一 LDQ 行持续保留同一 ROB 索引，没有接受新 AG、重分配该行或替换该 ROB 项。首次写回为延迟状态，最后一次写回的 `second` 为真。上述局部测试覆盖这一危险窗口，不能据此假设该窗口不可达。测试台在 Load 端口与 PRF 之间直接接线，其余执行端口空闲。

[RTL 复现](../verification/tests/huma_retry_tb.sv) 另将同一寄存器读口、执行与写回端口接入实际 `prf_bypass`，再送入 `agu`，偏移为 −128。执行 `bash scripts/huma_retry_test.sh` 的 16 组测试全部通过。8 组延迟完成测试中，异代次及代次回绕各覆盖 TLB miss 与 MMIO。四组晚响应的地址均从 `0x800003c0` 变为 `0x7fffffc0`，跨越虚拟页。四组提前响应的对照测试中，两次地址均为 `0x7fffffc0`。读使能和发射是测试台激励，尚未证明整核会到达该窗口或错误退休。

[except_deferred_read](HumaDutProofScope.v) 单独给出条件定理。其局部排除 `prf_mismatch` 要求选中退休指令的实际源、非零物理寄存器、唤醒和 LDQ/ROB 历史关联，延迟双写与完成写回构成相邻非空写回，读值与该版本最终值不同。同时要求普通翻译请求的实际 VPN 已改变，或普通消费者通过了相关性筛选且现有结果一致性引理不能消除冲突。该条件不读取断言输出，不排除同值写回或单独的回绕。它可能排除最终结果仍相同的读值冲突，不能解释为每次排除都产生 ISA 错误。原有 `joint_remaining` 不依赖这一排除。

### LDQ 首次 PA 写入与缓存返回同拍（已排除）

[抽象模型](../scripts/huma_load_prior_offset.py) 忽略流水线时序时，对 LB、LBU 的偏移 1、2、3 和 LH、LHU 的偏移 2 找到了 8 个差异见证。例如 LBU 偏移 1、返回字 0x00000100，按旧 PA 零偏移取到 0，按实际地址取到 1。

[exclusive 与 no_hit](HumaDutPipelineLoadFinalSample.v) 已在合法 RV32IM 轨迹上证明同一 LDQ 行不能同时接收缓存数据和写入 PA。新地址生成时行状态为 1，重放时行状态为 2 且没有匹配的 L2 请求，两者都不允许缓存返回使能。上述见证无法满足实际时序，未引入 assume。此结论不排除下述跨代次双写。

### LDQ-WRAP

运行 [重试测试](../scripts/huma_retry_test.sh) 的 `+wrap` 组。旧请求被写回 FIFO 阻塞，冲刷后再分配并冲刷 14 次同一槽，最后一次分配和发射使 4 位代次正好增加 16。两个返回 ID 都是 0x85。DTLB miss 与 MMIO 两种首口激励均复现 ROB 5、PRF 7 的异值双写。提前响应的对照组只写新值。没有强置内部状态，测试台驱动分派、地址、翻译响应和总线时序。该证据限于加载流水线和缓存，未证明整机可达或最终退休错误。

[ProofScope.recycled](HumaDutProofScope.v) 结合实际 WB3 扩展值不同、同槽请求代次回绕、两条缓存轨迹和阻塞窗口。通过 `prior` 与 `linked` 进一步要求选中的非中断消费者依赖寄存器输入，并有对应源版本、唤醒端口和 ROB 归属。仅回绕、仅延迟或同值返回都不排除。旧 `verified` 接口使用该排除条件。

[联合证明](HumaDutProofScope.v) 在真实异值双写上保留消费者检查。[必要条件](HumaDutPipelineConsumerTwin.v) 要求同拍两个有效的 `mem_result` 具有相同 ROB 和非零物理目标，且与当前消费者的源和唤醒记录相连。该条件由合法轨迹推出，未假设双写不可达，也未把双写本身当作退休错误。冲突命中当前消费者时，整数仅在实际完成拍对应的发射记录存在所用源冲突且读值改变时[比较实际获准发射与参考版本的运算结果](HumaDutPipelineIntegerGrant.v)，控制流按[发射端影响](HumaDutPipelineBranchBundle.v)判定，条件分支方向翻转时偏移 4 仍通过，JALR 保留清除最低位后目标相同的情况。Store 和 Load 地址分别归约到 [STA](HumaDutPipelineStoreBase.v) 和 [Load](HumaDutPipelineLoadBase.v) 的实际基址低位。Store 数据只比较有效写宽，Load 自身按[有效返回口的置位](HumaDutPipelineLoadBits.v)检查。局部复现的两个值 0x80000400 和 0x80000040 按位或为 0x80000440，与任一单口均不同。该计算不确定整机退休时的参考值。允许写回相同、窄写仅高位不同等不影响结果的情况。以上判据均由端口双向证明得到，未将局部复现扩大成整机可达性结论。

在 [Yosys 局部模型](../scripts/huma_epoch_sat.py) 中，将第 5 行的 rs_raw 接到最后一个匹配端口，使用独立的高位优先掩码核对选择。填充持续到第 13 拍的见证中，第 14 拍 grant5 为 0101，行内与选中代次均为 4，选中字为 0x80000040，stale 为 1。第 15 拍写回口 2 等于从选中字提取的 0x80000040，写回口 0 为 0x80000400。该模型用地址模拟缓存内容，端口编号 0 至 3 对应证明中的 14 至 17。模型的分配和发射由外部驱动，拍号不能直接套用整核复位下界。

[LoadSelect.match_slot 和 unique](HumaDutPipelineLoadSelect.v) 在实际 64 行证明响应代次和原始数据使用同一最高编号匹配端口。[EpochMixed.mixed](HumaDutPipelineEpochMixed.v) 把 WB3 混合情况定位到低编号旧代次响应与较高编号当前代次响应，后者正是选中端口。若选中端口的请求反而更早，则写回拍号至少为 52。两端口均保留原始请求和竞争历史。

`PipelineWriteFault.mismatch s p n a x y` 要求 p=j+2，两个 mem_result 的 ROB 同为 n、目标同为非零 a 且 x≠y。此时加载队列行 q 已发送、索引为 n、处在 WB3。前一拍端口 14 至 17 中有两条不同端口对 q 的有效非预取命中，均满足 rs_ok，恰好一条的代次等于行内代次。只在 `PipelineWriteFault.compare` 局部以该谓词的否定为前提。较早入口的 remaining 仍含两条均过期或均匹配的情形。没有向全局轨迹或 #23 增加假设。[PipelineWriteClass.classify](HumaDutPipelineWriteClass.v) 不要求否定 mismatch，直接给出同值、混合命中差异、剩余异值冲突三种分支。

`PipelineWriteResource.compare` 保留无需此排除的结论。`PipelineWriteFault.trace` 进一步从冲突历史推出旧请求受阻、取消、重新分配和新请求的时序约束。取消发生在 u 时，重新分配 t 至少为 u+5，新请求至少在 t+3。

[PipelineWriteCurrent.uniform](HumaDutPipelineWriteCurrent.v) 由 WB3 的实际使能及返回代次比较，证明非混合冲突中所有命中均匹配当前代次。对这一剩余分支，[PipelineEpochForty.classify](HumaDutPipelineEpochForty.v) 证明请求来源的代次至少回绕一周，间隔至少 40 拍且经历至少 13 拍竞争。该分支由下述独立回绕实验处理。仅有两个返回端口或长时间竞争也不足以认定发生异值写回。

[LoadConsensus.equivalent](HumaDutPipelineLoadConsensus.v) 从实际 `mem_result`、通道选择及无页故障证明，写回稳定性使用的 `permitted` 等价于匹配的 WB3 端口间没有异值。比较点在取字节和扩展之后。[LoadHazard.trace](HumaDutPipelineLoadHazard.v) 将异值追到同一槽的冲刷、重试、再次分配及双返回。`incident` 仅包含混合代次并且匹配端口确实异值的情况。`wraps` 保留为单独义务，未用混合代次反例排除。若不需要全局窗口，[PulseCheck](HumaDutPipelinePulseCheck.v) 可按源版本、实际唤醒端口和 ROB 归属限定检查范围。

### 普通指令退休同拍的 SEIP 变化

[IdleSoc.sv](../verification/tests/IdleSoc.sv) 的 SEIP 测试从整机复位开始，首条指令为 `00100093`（`addi x1,x0,1`），后续均为 NOP。定时器保持为零，没有 CSR 指令。第 27 拍 ROB 仅第 0 槽有效，外部 SEIP 注入使能一直为 1。[测试脚本](../scripts/huma_idle_soc.py) 对上升和下降各检查三个时刻。下降测试从第 15 拍开始保持高电平，直到指定拍拉低。

| SEIP 变化时刻 | 第 28 拍 MIP 上升测试（DUT / 参考） | 第 28 拍 MIP 下降测试（DUT / 参考） | 失败断言 |
|---|---|---|---|
| 第 26 拍 | 0x200 / 0x200 | 0 / 0 | 无 |
| 第 27 拍 | 0x200 / 0 | 0 / 0x200 | #37、#51 |
| 第 28 拍 | 0 / 0 | 0x200 / 0x200 | 无 |

第 27 拍两种方向都没有异常或中断，双方下一 PC 均为 4。第 37、51 项共同检查 MIP，差异仅为第 9 位。[PipelineSeipTerminal.pair 和 difference](HumaDutPipelineSeipTerminal.v) 证明在合法 RV32IM 轨迹的选中非 CSR 退休槽上，两项检查同时失败的充要条件是选中最后一个退休槽、注入有效、引脚 5 与退休前 MIP 第 9 位不同。`split_fields` 把该条件从非 CSR 的 `terminal` 判据中单独分离。没有加入引脚稳定假设。

### 纯读 CSR 的 SEIP 采样与退休

复用前述测试台，只改变首条指令。第 26 拍 CSR 执行口 `re=1`、`we=0`。第 27 拍 `commit=1`、`pending=0`、`commit_fire=0`，没有旧命令写入。SEIP 上升和下降的结果一致。

| 首条指令 | 第 26 拍变化 | 第 27 拍变化 | 第 28 拍变化 |
|---|---|---|---|
| `340020f3`，`csrrs x1,mscratch,x0` | 通过 | #37、#51 | 通过 |
| `344020f3`，`csrrs x1,mip,x0` | #69、#70 | #37、#51 | 通过 |

第 26 拍变化时，MIP 的执行读数和退休前的参考读数相差第 9 位，退休后 MIP 比较通过。第 27 拍变化时，读数据比较通过，退休后 MIP 相差第 9 位。可单独运行 `build/huma-idle-soc/obj/VIdleSoc +i0=344020f3 +rise=26 +verilator+error+limit+100`，把 `+rise` 改为 27 可切换失败的断言组。

[PipelineSeipRead.split_bank](HumaDutPipelineSeipRead.v) 将纯读时外部注入导致的 SEIP 变化和历史 CSR 写命令的有效变化分开。只读时前者足以使 checker 失败。[PipelineSeipSampleGap.data69](HumaDutPipelineSeipSampleGap.v) 则将 #69 的失败条件分解为采样窗口内的 SEIP 差异和其余读数据条件。SEIP 采样只影响非零目的寄存器读取 MIP 或读取已委派 SEIP 的 SIP。恢复周期连续阻塞提交时，`sampled` 比较实际采样时与退休前的位值，允许中间改变后恢复。#70 的同时失败由上述整机仿真验证。

### 纯读 MIP 时 MTIP 与 MEIP 的采样

首条指令为 `344020f3`（`csrrs x1,mip,x0`）。运行 `bash scripts/huma_idle_soc.sh` 后，可用 `build/huma-idle-soc/obj/VIdleSoc +pin=7 +i0=344020f3 +rise=26 +verilator+error+limit+100` 复现。MEIP 采用 `+pin=11`，下降沿采用 `+rise=15 +fall=26`。

| 第 26 拍变化的位 | 上升时写回数据（DUT / 参考） | 下降时写回数据（DUT / 参考） | 失败断言 |
|---|---|---|---|
| MTIP | 0 / 0x80 | 0x80 / 0 | #69、#70 |
| MEIP | 0 / 0x800 | 0x800 / 0 | #69、#70 |

这里没有异常或中断，两侧下一 PC 都是 4。将变化移到第 25 或 27 拍，两侧读数相同。保持第 26 拍变化，改用 `34402073`（目的寄存器 x0）或 `340020f3`（读取 MSCRATCH）也都通过。[脚本](../scripts/huma_idle_soc.py) 的 20 组 MTIP、MEIP 测试逐项检查写回值、执行与提交时序及失败断言。

[PipelineMipSampleGap.split_bank](HumaDutPipelineMipSampleGap.v) 从原有读数条件中分离 MIP 地址 0x344、目的寄存器非零且 MTIP 或 MEIP 有采样差异的情况。`sampled` 比较实际采样时与退休前的两位，允许中间变化后恢复。`data69` 给出正常 CSR 操作的 #69 等价判据，`failed` 证明该差异足以使整组 checker 失败。表中 #70 的同时失败来自仿真。

### 只读 CSR 退休时的历史写命令

**CSR-STALE 在 RV32 整机复位后可复现。** [测试台](../verification/tests/IdleSoc.sv) 实例化 `soc_top` 和 CheckerWithAction，固定选择第 0 槽。历史写测试仅通过 DDR 返回指令、驱动复位和定时器输入。运行 [`bash scripts/huma_idle_soc.sh`](../scripts/huma_idle_soc.sh)，[测试脚本](../scripts/huma_idle_soc.py) 核对 29 组历史写、6 组普通退休 SEIP 和 12 组纯读 CSR 的断言编号，并在目标中断时序下检查缓冲器和提交事件。每组记录在 `build/huma-idle-soc/`。

四条指令即可触发 #34。前 35 拍置高 MTIP，让首条指令读得 0x80。第 107 拍再次置高一个周期。MTVEC 复位值为 0，中断处理程序复用首条指令。

| PC | 指令字 | 操作 |
|---|---|---|
| 0 | `344020f3` | `csrrs x1,mip,x0` |
| 4 | `30409073` | `csrrw x0,mie,x1` |
| 8 | `30045073` | `csrrwi x0,mstatus,8` |
| 12 | `3400d073` | `csrrwi x0,mscratch,1` |

第 107 拍，执行单元发出对 MSCRATCH 的写命令。第 108 拍发生定时器中断，`commit=0`、`drop=0`，RV32 写缓冲保留该命令。第 134 拍重新执行首条纯读指令，`we=0`。第 135 拍提交时 `commit_fire=1`，写地址仍为 0x340。第 136 拍 DUT 的 MSCRATCH 为 1，参考值为 0，只有 #34 失败。中断提前或推迟一拍、取消中断、写入相同值或仅改变被屏蔽的位，均未触发断言。

将第四条改为向 21 个地址分别执行立即数为 2 的 CSRRWI，其中 19 个地址重现断言失败。SIE 和 SIP 在 MIDELEG 为零时保持原值。在第三条之前插入 `30315073`（`csrrwi x0,mideleg,2`），改在第 134 拍注入中断，SIE 触发 #38、#50，SIP 触发 #37、#51。整机共验证 22 组预期失败和 7 组无失败对照。上述周期编号对应本测试的 DDR 握手与复位时序。

[PipelineZicsrHistory.failed](HumaDutPipelineZicsrHistory.v) 在合法轨迹、RV32IM 条件和只读 CSR 退休操作下证明，只要 [changes](HumaDutPipelineZicsrIdle.v) 非零，整个 checker 就不能通过。`bank` 进一步证明正常许可时 #26–61 全部通过当且仅当外部 SEIP 稳定且 `changes=0`。`eliminate` 将这一条件归约到冲刷前已发射且仍未清除的写命令，核对其地址、操作数及有效写位。`quiet` 则在相应时间窗中没有中断与页故障时推出 `changes=0`。这些定理没有把残留命令一律排除。复位反例由整机仿真取得，未在 Rocq 中逐周期构造这条轨迹。

[SeipLeak.readonly](HumaDutPipelineSeipLeak.v) 对已实现地址、非 trap 的只读 CSR 指令证明 #37 和 #51 分别等价于外部 SEIP 条件成立且无 `leak`。仅当存在未清除的命令，而且它实际改变位 1、5 或未被外部注入覆盖的位 9 时，才计入 `leak`。[Survivor.spill](HumaDutPipelineSeipSurvivor.v) 追溯到此前同地址命令。[Trigger.fault](HumaDutPipelineSeipTrigger.v) 已在指定时序下证明 #37、#51 同时失败。具体条件是此前实际 CSR 执行使能为 1，之后唯一一次冲刷为中断抢占，期间持续运行，抢占的第 0 槽指令为 CSRRWI mip 且立即数位 1 不同于只读退休前的 SSIP。无需假设写缓冲有效或提交仲裁的结果。

[局部复现](../verification/tests/HumaCsrResidual.sv) 使用实际 RV32 的 CSR、EXU 请求和 ROB 提交及陷阱控制模块。执行 `bash scripts/huma_csr_residual.sh`，普通只读对照下 MIP 保持 0。CSRRWI mip,2 同拍触发外部机器中断后，下一拍 commit=0、drop=0，缓冲有效。空闲 20 拍后 CSRRS mip,x0 返回 0，退休时旧命令却使 MIP 变为 2。此例由外部提供队首和发射输入，尚未证明从整核复位可达。详细波形与条件见 [CSR 记录](HumaCsr.md#第-3751-项的只读-csr-冲突)。

### Sv32 取指复用旧 ITLB 表项时的 #7

运行 `bash scripts/huma_root_soc.sh`，查看 `build/huma-root-soc/summary.log` 和同目录的逐例日志。
[整机测试台](../verification/tests/RootSoc.sv) 从复位执行 ROM，通过内存总线提供身份映射的页表。
[测试脚本](../scripts/huma_root_soc.py) 交叉覆盖一级大页、二级小页、根页号变化、ASID 变化、全局映射和 SFENCE.VMA，共 32 例。
M 态设置 MPP=S、mepc=0x40、satp=0x80000001 后执行 MRET。S 态在 PC=0x40 写 satp，PC=0x44 执行 ADDI 或 SFENCE.VMA。

- 16 例保持根页号不变，另 4 例切换根页号并改变非全局映射的 ASID，均未触发断言。
- 12 例切换到根页号 2，且复用 ASID 或使用全局映射，只有 #7 失败。首次差异在 PC=0x44，一级大页为第 305 拍，二级小页为第 325 拍。原始根 PTE 读取地址为 0x1000，参考模型按新 satp 请求 0x2000。二级小页的第二次读取两边均为 0x3000。
- SFENCE.VMA 自身仍从旧翻译取指。该指令退休后，PC=0x48 起根 PTE 地址均为 0x2000。不执行 SFENCE.VMA 的对照组中，后续取指继续复用旧记录。

在取指翻译开启且检查器比较取指地址时，精确差异条件为所选退休记录中一级 PTE 地址的位 31:12 与该指令执行前 satp 的位 19:0 不等。
这同时覆盖更早填入的旧记录，无需限定相邻指令写过 satp，也无需排除全部切换、全局页或 SFENCE.VMA。
上述测试使用相同的物理映射，失败涉及页表访问记录的比较。数据端仍按下节的独立证据处理。

## 局部证据与适用范围

### Sv32 根页表切换后的旧 DTLB 命中

[七端口 DTLB 局部测试](../verification/tests/HumaRootSwitch.sv) 可由 `bash scripts/huma_root_switch.sh` 复现。测试向 RV32 的 `tlb_mmu_core` 提供成功的 PTW 响应，再施加一次 cancel，把 satp 根页号从 0x80000 换到 0x80001。读写口同时访问 0x40010434。八组输入覆盖全局位、ASID 是否变化以及是否执行 SFENCE.VMA。

- 非全局映射在未执行 SFENCE.VMA 且复用 ASID 时命中旧项，物理地址仍为 0x81234434。改用另一 ASID 会触发新请求。
- 全局映射未执行 SFENCE.VMA 时，即使 ASID 不同也会命中旧项。即使两棵页表映射到同一物理页，比较页表读取地址仍可能失败。
- 施加 SFENCE.VMA 的四组均重新请求根页号 0x80001。

[PipelineRootSwitch.exact 和 root_switch](HumaDutPipelineRootSwitch.v) 在 VPN 高十位一致时证明一级页表地址相等恰好要求原根页号与当前 satp 根页号低二十位一致。用上述旧记录和新 satp 计算，原读取地址为 0x80000400，检查器请求地址为 0x80001400。测试直接驱动翻译单元的控制和 PTW 响应，尚未证明整机可以从复位到达该退休比较，此局部测试本身不作为排除依据。整机复现及精确条件见 [DTLB 根切换](#dtlb-根切换与-3)。

### 局部引理与顶层前提的区别


- [缓存 S1 四拍实例](INVARIANTS.md) 在每拍新请求低六位互异、无预取和填充且忙端口不发新请求时，仍可令不同代次的两个请求在不同端口占用同一 LDQ 编号。尚未证明整核可达，也未比较最终数据。保留 [PipelineLoadPending.compare](HumaDutPipelineLoadPending.v) 的跨拍 pending 分支，未将其加入 assume。

- 顶层已将旧 TLB 根表、投机加载异值写回及实际旁路读值冲突分开。不能假定任意两次投机写回都相同。SATP 的 RV64 门控不适用于这个 RV32 版本。
- SMT 模块反例仅用于筛选。[筛选记录](INVARIANTS.md) 的拒绝项不自动成为 DUT 与 ISA 的差异。
- `PipelineNormal.request`、`OrdinaryEntry.clear`、`PipelineWalk.request` 等仍是条件定理的适用范围。内核复核通过和未引入公理都不能代替消除这些前提。

### SEQ-LINE 行尾截断

`bash scripts/huma_seq_line.sh` 在无页故障的 RV32 取指响应上复现了 PC 为 `0x8000003e`、有效掩码为 1 时顺序地址为 `0x80000040`，而 PC+4 为 `0x80000042`。此处为组件级见证。

完整 SoC 复现使用 `bash scripts/huma_return_soc.sh` 中的 [行尾测试](../scripts/huma_line_soc.py)。从复位执行 `800000b7 03e08067`，其余地址填 NOP。前 60 拍选择槽 1，随后选择槽 0，避免先在 JALR 拍检查出未对齐目标的异常差异。选槽不影响处理器执行。第 75 拍退休 PC 为 `0x8000003e`，DUT 和参考的 NPC 都为 `0x80000042`，下一次观察到的退休 PC 为 `0x80000040`。至第 115 拍仅 `huma_pc.svh:50` 报错。对照组改为 `03c08067`，从 `0x8000003c` 顺序到 `0x80000040`，无报错。

[Rocq 整机定理](HumaDutPipelineAdjacentContinuity.v) `ports` 在合法 RV32IM 轨迹上证明了 #73–79 的精确判据。对每个 i < 7，失败当且仅当 rst 为真、槽 i+1 有效、两槽 FTQ 索引不同、槽 i 没有后端恢复、其 FTQ 预测方向为假且 PC mod 64 大于 60。此时行首截断造成的字节差为 PC mod 4。所有转移目标比较均已消去。

同拍复现也使用上述 SoC 脚本。对 g=0 至 6，JALR 目标为 0x80000000 加 58−4g。目标处连续两条 DIVU x1,x1,x0（0200d0b3）延迟退休，后接 g 条 NOP 到行尾。每组仅触发 huma_pc.svh 第 53 行，槽 g 的 NPC 为 0x80000042，槽 g+1 的实际 PC 为 0x80000040。目标减 2 的七组对照均不报错。日志为 build/huma-return-soc/adjacent_*.log。

[跨拍 #71](HumaDutPipelineCrossLine.v) 同样只在行尾截断时失配。当前复位释放且首槽有效，存在连续释放复位区间内的上一次退休记录，上次退休无全冲刷，末槽没有后端分支恢复、预测方向为假且 PC mod 64 大于 60，本次首槽 lane 为 0。跨拍和同拍条件分别由 `PipelineDiagnostics.previous` 和 `PipelineAdjacentContinuity.ports` 双向证明。顶层 `PipelineDiagnostics.conflict` 还包含 #113，未把这些事件设为全局公理。


### CSR 读值与实际写回

MXL=2 时，CSRRS、CSRRC 及其立即数形式若实际写入，参考[读改写路径](HumaDutPipelineZicsrRetire.v)以零为旧值，置位得到操作数，清位得到零。MIP/SIP 的 GPR 返回仍走独立采样路径。顶层分别判定返回值和掩码处理后的写入结果，保留结果相同的情况。从复位运行的整机测试已覆盖此分支，固定选择第 0 槽时，先出现 MISA 写入的 #28。

[返回值判据](HumaDutPipelineZicsrReturn.v) 已将非零 rd 的读值差异纳入结论。MIP/SIP 的[实际写回采样拍](HumaDutPipelineZicsrSample.v)与退休拍之间，只有相关引脚最后一次有效更新改变了采样位才会造成返回差异。[双向判据](HumaDutPipelineZicsrPins.v) 对 MIP 检查位 11、9、7，对 SIP 仅检查已委托的位 9，允许中间变化后恢复。其余地址在 MXL=2 时参考返回低 32 位为零，见[读口选择](HumaDutPipelineZicsrBypass.v)。正常位宽下，MEPC 检查低两位，SEPC 按退休前 MISA.C 检查低一位或两位（[已证明与 72518 的对应关系](HumaDutPipelineZicsrReadState.v)），MTVEC 检查 bit 1，MISA、MSTATUS、SSTATUS 分别检查 0x3c000000、0xff81e615、0x80000011 掩码下的位是否为零。这些是条件等价证明，未将所有差异组合视为整机可达的反例。

[PipelineCsrReadGap](HumaDutPipelineCsrReadGap.v) 把上述非 MIP/SIP 的读差异限制到目的寄存器非零且差异位非零的 CSR 指令。正常宽度下，`plain` 证明六个地址以外没有读差异。用 [StatusShadow.replay](HumaDutStatusShadow.v) 回溯实际写入后，MSTATUS 的可达差异掩码缩为 0x8001e011。[测试脚本](../scripts/huma_idle_soc.py) 逐位置位后读取，以下 19 例读时均有 #69、#70。表中另列读之前已经发生的失败。

| 地址 | 逐一测试的位 | 先前的失败断言 |
|---|---|---|
| MSTATUS | 0、4、13、14、15、16、31 | #33、#49 |
| SSTATUS | 0、4、31 | #33、#49 |
| MISA | 26、27、28、29 | #28 |
| MTVEC | 1 | #35 |
| MEPC | 0、1 | #39 |
| SEPC | 0、1 | 位 0 为 #47，位 1 无 |

最短的独立读差异用 `14115073 141020f3` 复现。写 SEPC=2 时检查通过。此时 MISA.C=0，读回时 DUT 为 2，参考为 0。保持首条指令，第二条改用 `14126073` 或 `14127073`，即用立即数 4 置位或清位，只有 #47 失败。将立即数改为 2 则都通过。这里的差异位只有 bit 1，操作数覆盖该位时结果重新一致。

对于 MXL=2，使用 `800000b7 30109073` 写 MISA 后再测试。脚本逐一读取 19 个非 MIP/SIP 地址，DUT 均返回非零值，参考均返回零。固定选择第 0 槽时，全部在写 MISA 时先有 #28。写 MTVEC、MEPC 时分别另有 #35、#39，写 MHARTID 时另有 #24、#25、#32、#33、#39、#40、#49。MSCRATCH 原值为 0、目的寄存器为 x0 或 MXL 改为 1 的三组对照读均通过。另测 `800000b7 30109073 34015073 34002173` 加 `+observe=90`，前 90 拍观察第 1 槽，随后观察第 0 槽。前三条指令退休时均仅第 0 槽有效，因此在该观察轨迹中首次失败为读取 MSCRATCH 的 #69、#70。此时写回值为 2 / 0。选槽不改变处理器执行。

[PipelineCsrWriteGap](HumaDutPipelineCsrWriteGap.v) 分开检查保留位差异和读改写保留下来的旧值位。MISA 比较完整新旧值，MTVEC 比较 bit 1，MEPC 比较低两位，SEPC 检查新值 bit 0 并处理上述 bit 1 的读依赖。MXL=2 时，普通读改写的差异位为旧值中操作数为零的位。有保留位时只对可写位应用这条规则。脚本在 17 个地址分别测试 CSRRSI 和 CSRRCI，均先有 #28。以 MSCRATCH 原值 2 为例，操作数 1 时两种命令写入值分别为 3 / 1 和 2 / 0，均失败 #34。操作数为 2 时写入值分别为 2 / 2 和 0 / 0，均通过。

MEDELEG 在掩码 0xffff4400 上比较新旧值，对应的 18 个单比特写入均触发 #42。MXL=2 时还需比较掩码 0xbbff 上旧值未被操作数覆盖的部分。MSTATUS 和 SSTATUS 按目的寄存器是否为 x0 以及参考是否以零为旧值区分处理。状态判据包含只读位、共享位、MPP 修正与 SD 重算，`status_zero` 证明其为零与原写入条件等价。非零目的寄存器还需独立满足读值条件。脚本用 `04000093 30009073` 测试 bit 6，`000010b7 30009073` 测试 MPP=2，`000060b7 10009073` 测试 SD，`000060b7 30009173` 测试非零目的寄存器。四例均仅触发 #33 和 #49。

### CSR 写入时 MIP 的输入与旧值

[PipelineCsrPinGap.split_bank](HumaDutPipelineCsrPinGap.v) 将 CSR 写入剩余的 MIP 差异分解为位 1、5、9 的实际比较。位 9 的注入有效时，DUT 采用引脚 5。写 MIP 时参考采用 CSR 写入结果的位 9，写 SIP 或其他地址时参考采用退休前 MIP 的位 9。两值相等就允许该次注入。相应整机测试在第 27 拍退休，断言编号为 #37、#51。

| 首条指令 | SEIP 第 26 拍上升 | 第 27 拍上升 | 第 28 拍上升 |
|---|---|---|---|
| `34405073`，写 MIP=0 | 0x200 / 0，失败 | 0x200 / 0，失败 | 0 / 0，通过 |
| `14405073`，写 SIP=0 | 0x200 / 0x200，通过 | 0x200 / 0，失败 | 0 / 0，通过 |
| `34005073`，写 MSCRATCH=0 | 0x200 / 0x200，通过 | 0x200 / 0，失败 | 0 / 0，通过 |

表中为 DUT / 参考的 MIP 比较值。[脚本](../scripts/huma_idle_soc.py) 另测相同时刻的下降沿，以及 MXL=2 时 MIP 写入与有效注入相遇的情况。若无 SEIP 注入，脚本分别将 MIP 位 1、5、9 置位，再用立即数 1 进行 CSRRSI 或 CSRRCI。正常位宽时这些位均保持，比较通过。先写 MXL=2 时，参考从零开始计算，三个位分别出现差异。对 SIP 则仅在 MIDELEG 位 1 为 1 时发现位 1 差异，关闭委派时双方均保持原值。MXL=2 组在更早的 MISA 写入时均已有 #28。

### 采用分支或跳转的目标地址未对齐

运行 `bash scripts/huma_return_soc.sh`，其中 [跳转测试](../scripts/huma_branch_soc.py) 从复位开始执行
第 0 字的 ADDI x1,x0,1 和第 1 字的测试指令。复位后 misa 为 0x40141103，C 位为 0。
PC=4 的 JAL +6 和六种采用的条件分支把 NPC 设为 10，JALR x0,6(x0) 和
JALR x0,7(x0) 清除最低位后均得到 6。DUT 正常提交，参考进入异常并将 NPC 设为 0。
这 9 组在该退休沿均失败 #24、25、33、39、41、49。另 21 组对照包括未采用分支和对齐目标，
截至该沿均无失败。测试只比较至分支或跳转指令提交，后续从未对齐地址取指引发的错误不计入本项。

[ProofScope.jump_error](HumaDutProofScope.v) 限定被选中的普通退休、参考取指成功、
合法分支或跳转、C 位清零、原 PC 为偶数，以及 [目标对齐判定](HumaDutPipelineBranchLow.v) 失败。
该判定保留 JALR 最低位清零语义，未采用分支不会命中。

另用 `python3 scripts/huma_odd_branch_soc.py build/huma-irq-soc` 测试奇地址退休。
[脚本](../scripts/huma_odd_branch_soc.py) 将 MEPC 写成 9 后执行 MRET，或先执行
CSRRSI misa,4，再将 MEPC 写成 13 后执行 MRET。跳转指令从对应字的第 1 字节开始存放
（字节编号从 0 开始）。前者在到达目标前已有 #39、#24，后者已有 #28、#39、#24。
脚本分别核对这些先发错误与目标指令退休沿。

- C=0 和 C=1 时，JAL +8 与采用的 BEQ +8 各自提交奇数 NPC 17 和 21，参考均为 0。
- PC 为奇数时，JALR x0,6(x0) 和 JALR x0,7(x0) 仅在 C=0 时失败，NPC 为 6 / 0。
- 以上 6 组在目标沿均失败 #24、25、27、33、39、41、49。另 8 组在该沿通过，覆盖
  未采用的 BNE、立即数为 4 或 5 的 JALR，以及 C=1 时立即数为 6 或 7 的 JALR。

[PipelineBranchOdd.residual](HumaDutPipelineBranchOdd.v) 将其余目标对齐条件归约为
奇地址 PC 上采用的相对跳转，或奇地址 PC 上 C=0 且目标位 1 为 1 的 JALR。
该判据仅限支持的分支或跳转指令正常退休，命中时由同文件的 `unchecked` 证明 checker 失败。

### 无异常提交的特权指令与权限检查

运行 `bash scripts/huma_idle_soc.sh` 构建 IdleSoc，随后运行
`python3 scripts/huma_privileged_soc.py build/huma-idle-soc`。
本次用已有的 `build/huma-irq-soc/obj/VIdleSoc` 运行同一[脚本](../scripts/huma_privileged_soc.py)。
脚本从复位开始，固定观察第 0 槽，检查截至目标提交沿的所有错误和指令序列。
每例在二进制所在的构建目录生成 `privileged_*.log`。15 组中 10 组在目标沿首次失败，5 组对照通过。

两条最短反例分别在地址 0 放置 MRET（30200073）或 SRET（10200073）。
第 28 拍从 M 模式返回 U 模式，目标地址均为 0，检查通过。第 55 拍再次执行相同指令，
DUT 的 excp 和 irq 均为 0，参考报告异常，#25、27、33、40、49 失败。DUT 返回目标和
参考陷阱向量恰好同为 0，故 #24 通过。

下表中 U 模式另用 `34145073 30200073` 进入地址 8。S 模式用 LUI、ADDI、CSRW 设置
MSTATUS.MPP=1 和待测位，再用 `341a5073 30200073` 进入地址 20。所有差异均包含
#25、27、33、40、49，NPC 不同时另有 #24。

| 目标指令 | U 模式第 82 拍 DUT / 参考 NPC | S 模式第 145 拍失败条件 | 失败时 S 模式 DUT / 参考 NPC |
|---|---|---|---|
| MRET | 8 / 0 | MPP 已清零，当前模式为 S | 20 / 0 |
| SRET | 0 / 0 | TSR=1 | 0 / 0 |
| WFI | 12 / 0 | TW=1 | 24 / 0 |
| SFENCE.VMA x0,x0 | 12 / 0 | TVM=1 | 24 / 0 |

S 模式分别清除 TSR、TW、TVM 后，对应三例通过。M 模式直接执行 WFI、SFENCE.VMA 也通过。
这里记录的 WFI 权限行为以当前 CheckerWithAction 为准。

[PipelineReturnGap](HumaDutPipelineReturnGap.v) 和 [PipelinePrivGap](HumaDutPipelinePrivGap.v)
只在选中提交、DUT 无陷阱且操作码和当前权限命中时分离这两类差异。
各自的 `unchecked` 证明此时整组检查必失败，`failure` 证明无漏报中断时 #25 必失败。
合法权限仍须满足取指接受条件。两个 `split_access` 都保留其余指令原有的检查条件。

### 非法子编码正常退休

[整机脚本](../scripts/huma_encoding_soc.py) 对复位后 PC=0 的首条指令比较退休记录。44 组非法子编码均以 DUT `excp=0`、`irq=0` 退休，而参考触发异常。以下各组均报 #25、#33、#40、#49。表中列出同时失败的其他断言。分支和 JALR 可重定向到 PC=0，脚本仅统计首条退休及此前的错误。

| 指令类 | 测试范围 | 示例指令字 | 其他失败断言 |
|---|---|---|---|
| OP | funct7=2 的全部 funct3，funct7=32 且 funct3 不为 0、5 | `040000b3` | #24、#67 |
| OP-IMM | 移位高 7 位为 1 或 33，以及左移高 7 位为 32 | `02001093` | #24、#67 |
| JALR | funct3 为 1 至 7 | `000010e7` | #67 |
| BRANCH | funct3 为 2 或 3 | `00002063` | 无 |
| FENCE | funct3 为 2 至 7 | `0000200f` | #24 |
| LOAD | funct3 为 3、6、7 | `00003083` | #17、#24、#67 |
| STORE | funct3 为 3 至 7 | `00003023` | #18、#24 |
| SYSTEM | 保留系统操作及 funct3=4 | `00200073`、`00004073` | #24 |

例如，`build/huma-idle-soc/obj/VIdleSoc +rise=90 +i0=040000b3 +verilator+error+limit+100` 在第 28 拍报错。SEIP 在测试结束前保持为零。10 组合法对照覆盖 LUI、AUIPC、立即数、移位、寄存器运算与乘除，均通过。DUT 对 OP-IMM 直接按主操作码选用整数执行类，对 OP 则以 funct7=1 区分乘除和普通算术。这些选择没有保证移位高位和其余 funct7 合法。

[PipelineEncodingGap.integer_case](HumaDutPipelineEncodingGap.v) 证明在 OP 或 OP-IMM 非陷阱退休时，该差异条件恰好等价于指令不满足 `GprPositiveLookup.encoding`。`unchecked` 在合法轨迹和 RV32IM 范围内从差异推出整组 checker 失败。`exact` 保留主操作码范围和数据权限要求。测试给出可复现的具体编码，定理没有假设所有非法编码都能到达退休。

### 非法指令陷阱的 MTVAL 和 STVAL

运行 `python3 scripts/huma_illegal_tval_soc.py build/huma-irq-soc`，也可使用
`bash scripts/huma_idle_soc.sh` 构建的 `build/huma-idle-soc`。
[测试](../scripts/huma_illegal_tval_soc.py) 先执行 CSRWI MEDELEG,0 或 4，再执行
`34165073 30200073`，以 U 模式在地址 12 执行下列指令。第 109 拍均上报异常、无中断，
双方 NPC 都为 0。表中列出截至该拍的全部失败，原始输出保存为 `illegal_tval_*.log`。

| 指令字 | MEDELEG=0，陷入 M 模式 | MEDELEG=4，委派到 S 模式 |
|---|---|---|
| 399020f3、7b0020f3、ffffffff | #41 | 通过 |
| 00010000、dead0001 | #41 | #48 |
| 00000000 | 通过 | 通过 |

[PipelineIllegalGap](HumaDutPipelineIllegalGap.v) 在 ROB 异常标签为 128 时检查
ROB 载荷第 114 至 145 位。当前参考模型在未委派时写零。委派时，指令低两位为 3 则写
完整指令，否则只写低 16 位。定理 `original` 说明载荷等于原指令时，未委派的差异
恰为非零指令，委派的差异恰为低两位不等于 3 且高半字非零。`split_report` 直接使用
实际载荷，因此也覆盖载荷曾被改写的情况。`unchecked` 在前一拍内部断言 #113 通过时
证明差异必导致当前检查失败。该结论针对当前参考模型，不假定 ISA 唯一规定非法指令的 TVAL。

### IRQ-EDGE 与同步异常的退休沿

[中断测试](../scripts/huma_irq_soc.py)、[同步异常测试](../scripts/huma_sync_soc.py) 和
[CSR 权限测试](../scripts/huma_csr_priv_soc.py) 共用 [IdleSoc](../verification/tests/IdleSoc.sv)。
运行 `bash scripts/huma_idle_soc.sh`。这些测试逐项比较从复位至指定事件沿的失败编号和周期。
ROM、DDR 响应与中断输入是外部激励。表中所有例子选择槽 0，编号从 0 开始。

| 事件 | 可复现的差异和对照 |
|---|---|
| MTIP 与 SEIP | 第 107 拍置 MTIP，第 108 拍改变 SEIP，第 109 拍报告中断。上升沿、下降沿都仅失败 #37、51，前后一拍改变都通过。引脚有效且值不同于退休前 MIP[9] 才分离。 |
| MTVEC 中断 | 第 136 拍 MTIP 的模式 2、3 分别跳到 2、28，参考为 0，均失败 #24。第 109 拍写 MTVEC 已先失败 #35。模式 0、1 分别正确跳到 0、28。 |
| STVEC 中断 | 使能并委派 SEIP，MRET 进入 U 态。第 152 拍模式 2、3 跳到 2、36，参考为 0，仅失败 #24。模式 0、1 通过。 |
| 奇地址中断 | MEPC 写入 0、1、2、3，随后 MRET。第 163 拍仅 1、3 的中断保存 PC 出现 #39。非零值另在第 109 拍写入触发 #39、第 136 拍返回触发 #24。 |
| 同步向量 | M 态 ECALL 与委派至 S 的 U 态 ECALL，在向量模式 1、2、3 都把原始低位带入 NPC，参考清零，失败 #24。模式 0 通过。MTVEC 模式 2、3 另有先发 #35。 |
| 同步 SEIP | 首条 ECALL 在第 27 拍改变 SEIP，次拍仅失败 #37、51，两种方向及早晚一拍对照均纳入测试。 |
| M 态委派 | MEDELEG[8] 置位时 M 态 ECALL 仅失败 #40。MEDELEG[2] 置位时在 M 态执行 399020f3 导致错误委派，失败 #27、33、39、40、45、47、48、49。页故障委派仍保留证明义务。 |
| EBREAK 与奇地址异常 | PC 为 4 的 EBREAK 仅失败 #41，PC 为 0 时通过。MEPC 写 1 后 MRET 再触发非法指令，第 82 拍失败 #39、41，另有先发 #39、24。 |

[ProofScope.event_failure](HumaDutProofScope.v) 覆盖中断沿差异。[PipelineSyncGap](HumaDutPipelineSyncGap.v)
在同步异常时分别判断所选向量、委派、SEIP、EPC 和 TVAL。断点的 TVAL 比较与其他异常的 EPC 偶数检查分开。

### CSR 权限与地址译码

先在 M 态执行 CSRRS x1,csr,x0，再由 MRET 回到同一条指令。U 态读取 21 个已知 CSR
全部被 DUT 正常提交，S 态读取其中 12 个机器级地址也正常提交。参考均报非法指令。
这 33 例分别于第 82 或 145 拍失败 #24、25、27、33、40、49、67，前面没有失败。
S 态访问 9 个主管级地址通过。设置 TVM 后再从 S 态读取 SATP 也触发同组断言。
M 态写 MHARTID 在第 28 拍失败 #24、25、33、40、49。
[PipelineCsrPrivilege](HumaDutPipelineCsrPrivilege.v) 检查权限级、TVM 与只读写入条件，
[PipelineCsrKnown](HumaDutPipelineCsrKnown.v) 从 DUT 证明无异常退休的 CSR 候选属于上述 21 个地址。
另测 399020f3 和 7b0020f3，双方都报异常，仅 #41 失败，这两例归入非法指令 TVAL 差异。

### 参考支持的 CSR 读取在 DUT 触发非法指令

[同一复现脚本](../scripts/huma_illegal_tval_soc.py) 另有六组独立测试，从复位在地址 0
执行 CSRRS x1,csr,x0。地址依次为 0x306、0x3a0、0xb00、0xc00、0xf11、0xf12。
第 28 拍 DUT 进入异常，NPC 为 0，参考正常执行，NPC 为 4。六例均首次失败
#24、25、33、40、41、49、67。输出保存在 `illegal_cause_*.log`。

[PipelineIllegalCause](HumaDutPipelineIllegalCause.v) 将异常标签 128 下的原因差异和
取指条件分开。[编码表](HumaDutPipelineIllegalCauseDecode.v) 从指令字提取五种格式的比较值，
并证明与参考合法译码行及选择器一致。[权限判据](HumaDutPipelineIllegalCausePermit.v)
对 CSR 检查参考模型的 241 个地址、地址规定的最低模式、只读写入限制、SATP 的 TVM 限制
以及调试区域，对 xRET、WFI 和 SFENCE.VMA 分别检查权限。只有实际选择非法指令异常且
指令编码与权限均被参考允许时才命中该差异。其余情形继续检查取指接受和 TVAL。
该差异与 TVAL 条件可同时命中，`unchecked` 证明在前一拍内部断言 #113 成立时整组检查必失败。

### 普通退休的非对齐访存

[整机测试](../scripts/huma_alignment_soc.py) 从复位执行 800000b7，将 x1 置为 0x80000000，
随后在 PC=4 对偏移 0 至 3 分别执行八种访存。LH、LHU、SH 在偏移 1、3，
LW、SW 在偏移 1、2、3 均正常退休，参考转入异常。7 次读失败 #17、24、25、33、39、40、41、49、67，
5 次写失败 #18、24、25、33、39、40、41、49。其余 20 次对照均通过至该指令退休。
[PipelineMemoryGap](HumaDutPipelineMemoryGap.v) 按实际选中的普通访存及有效地址低位判定。

### LR.W 在 RV32IM 配置下正常退休

[首指令测试](../scripts/huma_encoding_soc.py) 执行 100020af，周期 47 正常退休，
DUT 下一 PC 为 4，参考为 0，失败 #24、25、33、40、49、67。
另用 VIdleSoc +i0=800000b7 +i1=1000a12f 访问 DDR，周期 66 同样正常退休，
下一 PC 为 8，参考为 0，另失败 #39。仅凭无原子写请求无法排除 LR.W。

[PipelineMajorRetired.gap](HumaDutPipelineMajorRetired.v) 在选中退休的上下文中要求无陷阱、操作码为 47 且位 31 至 27 为 2。
该范围包含 LR 类保留子编码。范围的依据是从电路证明的 unchecked，全部命中均违反 checker。
failure 将 #25 的定位限定在没有遗漏中断时。其他原子指令没有按整个操作码排除。

### VM-PTR、VM-PPN 的整机取指复现

运行 `bash scripts/huma_root_soc.sh`。在原有 32 组根切换测试后，[取指测试](../scripts/huma_fetch_pte_soc.py) 从复位启动，MRET 后在 S 模式的 PC 0x40 执行 ADDI 或 ECALL。固定 satp=0x80000001。一级映射使用 0xcb，二级映射使用 0xc01 指针和 0xcb 叶项。每组仅改变一个 PTE 位。

- 超级页叶项、二级叶项或指针的 bit 30、31 分别置位，或指针的 U、A、D 单独置位，共 18 组。均在 PC 0x40 首先触发 #10。一级在第 242 拍，二级在第 262 拍。普通退休轨迹中失败集合为 #10、24、25、27、33、39、40、41、49、67，ECALL 轨迹中为 #10、40、41。
- 原始映射以及指针 G 或 bit 8 单独置位共 10 组，全部通过。脚本核对首个失败时刻、断言集合、指令和异常标记，输出到 `build/huma-root-soc/pte.log`。

[PipelineFetchGap](HumaDutPipelineFetchGap.v) 对照电路证明精确分解。仅在取指翻译开启、普通无陷阱退休或同步异常且 tag 非 64 时，排除根 PTE 的 PPN 高两位非零，或实际下钻时指针 U/A/D 任一置位、下级 PPN 高两位非零。取指页故障自身不要求此 PTE 条件。根地址的 #7 差异单独判断，不依赖 tag。没有把本排除推广到数据访问。

### VM-PTR、VM-PPN 的整机数据访问复现

[数据测试](../scripts/huma_data_pte_soc.py) 由 `bash scripts/huma_root_soc.sh` 运行。在 M 模式设置 satp=0x80000001、mstatus=0x20800，MPRV 使地址 0x100 的 LW、SW 使用 S 权限。取指不翻译。原始叶项为 0xcf，二级映射的指针为 0xc01。32 组测试结果在 `build/huma-root-soc/data.log`。

- 超级页叶项、下级叶项、指针的 bit 30 或 31，以及指针的 U、A、D 分别置位，18 组均在 PC 0x18 触发差异。LW 首先触发 #17，SW 首先触发 #18，随后还触发 #24、25、33、39、40、41、49，LW 另有 #67。
- 14 组对照均通过，包括叶项 U=1 导致实际页故障的四例、指针 G 或 bit 8 置位以及原始映射。

[PipelineDataGap.regular](HumaDutPipelineDataGap.v) 将这一差异从正常退休的数据翻译条件分离。只对启用数据翻译、无陷阱退休的 Load 或 Store 检查根 PPN 高两位，实际下钻时另检查指针 U/A/D 与下级 PPN 高两位。没有排除同步页故障、裸地址、非访存或未使用的下级记录。[普通访问权限](HumaDutPipelinePermissionOrigin.v) 已由真实端口证明。普通访问的索引比较仅在可能改变 VPN 的读值冲突下保留。

### DTLB 根切换与 #3

[数据根切换测试](../scripts/huma_data_root_soc.py) 先以 MPRV、MPP=S、satp=0x80000001 执行 LW，预热数据侧翻译。随后写回相同 satp 或更换为 0x80000002，两张根表内容一致，最后在相同虚拟地址执行 LW 或 SW。16 组覆盖一级、二级页表及是否插入 SFENCE.VMA。4 组换根且未刷新时只在最后的访存触发 #3，另 12 组通过。结果见 `build/huma-root-soc/data-root.log`。

[PipelineDataRoot.gap](HumaDutPipelineDataRoot.v) 仅排除普通无陷阱退休、翻译开启的 Load/Store，且要求数据记录非零、记录的根地址除以 4096 与当前 satp.PPN 低 20 位不同。排除条件不包含 VPN 索引或下级地址。下级物理页号已从 PTW 响应证明。两级索引仍须与实际有效地址对应。同步异常保持原有检查。

### 同步数据页故障的根表和委派差异

`bash scripts/huma_root_soc.sh` 还运行两组 MPRV 测试。两组均先设置 MPP=S，当前模式为 M。

- [根切换](../scripts/huma_fault_root_soc.py) 先用 LW 预热 DTLB，再对只读页执行 SW，或清除 MXR 后再从只执行页执行 LW。16 组中 4 组换根且未刷新，仅在页故障指令触发 #3。其余 12 组通过。陷阱返回地址为零时测试程序可能重跑，脚本逐次核对所有断言时刻。
- [委派](../scripts/huma_fault_deleg_soc.py) 使用 U=1 的叶项且 SUM=0，对 LW、SW 分别测试 medeleg 为零、只置 bit 13、只置 bit 15。12 组中 4 组设置了当前页故障对应的位，首先触发 #27，断言集合为 #27、33、39、40、41、45、47、48、49。其余 8 组通过。

[PipelineFaultRoot](HumaDutPipelineFaultRoot.v) 仅在数据翻译开启并有同步数据页故障时分离根地址不一致或当前 M 模式且相应委派位为一的情形。tag=16 对应 bit 15，tag=32 对应 bit 13。该结论复用了非零记录证明和下级页号证明。两级索引由同代翻译记录和诊断地址推出，访问权限拒绝由 [PipelineFaultDenied.both](HumaDutPipelineFaultDenied.v) 推出。

### 数据页故障与指令编码、地址对齐

[26 组整机验证](FAULT_WIDTH.md) 包含保留的加载、存储 funct3、LR.W 和未对齐半字、字访问，复现 #40 或 #40 与 #41。有效宽度且自然对齐的八组对照均通过。

[PipelineTranslationTail.synchronous](HumaDutPipelineTranslationTail.v) 仅在同步数据页故障且直接访问关闭时分离这些差异。[PipelineSyncOpcode](HumaDutPipelineSyncOpcode.v) 从 ROB 更新证明 tag 对应的操作码范围。[PipelineSyncWidth](HumaDutPipelineSyncWidth.v) 在此范围内证明原检查与排除保留宽度、opcode 47 且 funct5=2 的编码、非自然对齐并保留许可检查等价。LR 类只在仿真中实测 0x1000252f，其他编码的范围来自等价证明。没有将此排除用于正常退休或其他异常。


### 页故障时的读值冲突

[PipelineTranslationTail.read_error](HumaDutPipelineTranslationTail.v) 仅用于非直通的同步数据页故障。tag 32 对应 [Load](HumaDutPipelineDiagLoadRisk.v)，tag 16 对应 [Store](HumaDutPipelineDiagStaRisk.v)。在操作码及宽度有效时，诊断地址与有效地址相等当且仅当不存在相应风险。风险要求实际故障报告、同代发射与写回路径、非零基址标签、实际源读值改变、相邻两次写回符合延迟完成模式，且备选源与参考源的低 32 位不同。地址加法在模 2³² 下可消去同一立即数。未将许可失败、页表索引相等或诊断地址相等作为假设。

[延迟完成测试](../verification/tests/huma_retry_tb.sv) 直接复现旁路和 AGU 的异值，而非从复位开始的整机页故障。Rocq 等价定理说明这种读值差异若沿指定故障写回路径传播会改变诊断地址。整机能否到达每个具体组合仍未确定。
