# 从 RTL 筛选证明前提

从仓库根目录运行。需要 Python 3.11、带 read_slang 的 Pyosys（本次使用 0.72，放在 build/huma_deps）和 PATH 上的 Z3（本次使用 4.8.12）。第一个脚本通过 [huma_rv32.sh](../scripts/huma_rv32.sh) 校验 RV32 版本 b5a3b527。第二个脚本使用仓库中带 Sv32 的参考 RTL。

```sh
python3.11 scripts/huma_invariants.py
python3.11 scripts/huma_direct_smt.py
cd build/huma-invariants
z3 lp_ldq_ent.witness.smt2 > replay.txt
z3 induction.smt2
z3 ../huma-direct/integer.smt2
```

## 局部模型检查

[筛选脚本](../scripts/huma_invariants.py) 将展开后的组合逻辑和逐拍状态转移导出为位向量公式。每条候选分别检查任意初态下前提是否可满足、能否违反结论，再加复位前缀重做两次。时序模块从第 −2 拍拉低复位，第 −1 拍输入自由，第 0 拍起检查。组合模块不加前缀。结果在 `build/huma-invariants/screen.json`，含模型哈希、展开长度、公式和各项结果。每个模块的 `*.queries.smt2` 对应 `*.answers`，被拒绝项的 `*.witness.smt2` 对应 `*.traces`。

| 模块 | 检查范围 | 通过 | 反例 | 前提不可满足 |
|---|---|---:|---:|---:|
| prf_bypass | 18 个写回和 27 个执行来源，选 6 路分别测试竞争 | 9 | 12 | 0 |
| BusyView | dispatch_busy_table 标签 0、1、63、127，1 拍 | 8 | 4 | 8 |
| isu_wake_src | MUL 1 拍，DIV 16 拍，两路各自追踪 | 39 | 3 | 0 |
| lp_ldq_ent | LSU_PIPE=1 的第 0 项，1 拍 | 24 | 20 | 0 |
| 合计 | 127 条 | 80 | 39 | 8 |

通过要求任意初态下找不到违反结论的情况，并且前提在复位前缀后有实例。反例要求带前缀也能违反结论。其余不确定项会报告为 open，本次为零。输入没有上游约束，模块反例能否在整核出现仍须验证。不能据此添加 assume 或登记为 ISA 差异。

- [旁路](HumaDutPipelineBypass.v) 多路同时命中时做按位或。只要其他贡献没有增加置位，仍可取目标值。单一命中本身不足以推出没有竞争。
- [唤醒](HumaDutPipelineWakeDivAge.v) 要追踪分配命中和标签。MUL 槽 0 和 DIV 两槽均有请求编号与槽号不同的实例。[DIV 响应](HumaDutPipelineWakeDivResponse.v) 还要检查末端取消条件。
- [加载](HumaDutNpcDeepLdIqLsuSpan.v) 中 SPD 和 WBP 均不能独立排除页故障。若无重新分配且下一拍 pf 为零，则本拍 pf 和 tl_pf 均为零。若无重新分配且 tl_pf 置位，则结果被虚拟地址覆盖。
- LDQ 的 l2_ok 和 rs_ok 可以同时有效，此时队列选中的 L2 决策必为 DCW。若 l2_ok 且选中的决策为 WBD，则 rs_ok 为假且 st3 为 WB3。应答命中且 rs_ok 为真时，rs_busy 为真会进入 WBP，空闲才进入 WB3。lp_ldq 在多口同项时选最后一个有效端口，单个端口的决策仍需与队列选择建立联系。
- busy 的 8 条空前提同时要求未写入、唤醒清除和下一拍仍忙。不能把这种蕴含当成有效进展。

## 自动归纳

对 lp_ldq_ent 的 11 个状态、6 个字段和两个布尔值生成 132 条蕴含，再加入状态范围。复位后检查第 0 至 4 拍，排除 126 条。对余项取合取，逐项检查一步归纳，删除失败项后重新检查至稳定。此次 147 个查询，一轮稳定，保留项的前提均有覆盖。

保留项为状态值在 0 至 10，以及 ALLOC、SPD 各自蕴含 second、vio、lrsc 三位为零。`LdqView.sv` 用具名字段复查这组结论，避免完全依赖 SMT 位偏移。Yosys SAT 对 IDX 0 至 63 分别验证复位基例和任意输入下的一步保持，日志为 `ldq_0.log` 至 `ldq_63.log`。这组局部归纳结论尚未全部转成 Rocq，证明工程不导入求解器结果作为公理。

## 直通取指与 Store

[参考侧脚本](../scripts/huma_direct_smt.py) 实例化 [RiscvTrans](../verification/reference/CheckerWithAction.sv)。PC 四字节对齐，指令、31 个非零编号寄存器的值、特权编码、mstatus、satp 和 misa 自由。有效输入置一，外部中断、取指故障、页表响应和其他未指定输入为零。公式与结果在 `build/huma-direct/integer.smt2` 和 `integer.answers`。

- Bare 或 M 态下，合法 LUI、AUIPC、OP-IMM 和 RV32IM OP 未找到异常。M 态开启 Sv32 的乘除指令有覆盖，S 态无效根页表有陷入实例。
- 数据也直通时，SB、SH、SW 均有对齐实例。异常等价于地址未对齐，写使能等价于对齐。对齐时写地址等于 rs1 加符号扩展的 S 型偏移，宽度为 8、16 或 32，数据低相应位等于 rs2。此检查不比较无效高位或 DUT 总线字节选通。
- M 态开启 Sv32，MPRV 置位且 MPP 为 S 时，对齐 Store 仍可陷入。因此 [PipelineDirect.store_fault](HumaDutPipelineDirect.v) 分开要求数据直通。Rocq 使用实际轨迹与中断仲裁推导，适用条件见 [证明入口](README.md)。

## nextPC 和目标对齐

直通条件下，合法整数计算和对齐 Store 的下一 PC 均为 PC + 4。对 BEQ、BNE、BLT、BGE、BLTU、BGEU 分别检查有符号、无符号比较和是否采取分支。JAL 使用 J 型偏移，JALR 在相加后清除最低位。三类指令均在无异常时比较下一 PC，在所有情况下比较异常位。

最初固定按四字节检查目标对齐，三类都出现反例。参考模型取 misa 第 2 位决定是否允许半字对齐。修正为仅在 C 位为零且实际目标第 1 位为一时要求陷入，六种分支和两种跳转均未找到违反公式的实例。指令 0x0020006f 在 C 位为零时陷入，C 位为一时顺利跳转。可在 `build/huma-direct/cover.traces` 查找 `jal_plus_two_c0` 和 `jal_plus_two_c1`，用同目录下的 `cover.smt2` 重放。此项仅描述参考电路。

## PC-ALIGN 的物理断言

运行 `python3.11 scripts/huma_pc_sat.py`。在 Bare M 态、无 C、无中断或页故障时，[组合比较](../scripts/huma_pc_sat.py) 将译码器的类型、非法位与 BRU 的实际目标送入 rob_trap_ctrl。其余 ROB 字段和 single_commit 自由。检查结果为 ROB 异常位和陷阱值有效位均为零，冲刷等于 single_commit 与 flush_pipe 的合取。不能从冲刷单独推出发生了异常。对齐时检查参考 nextPC 和链接寄存器，未对齐时检查参考陷入、原因 0 及目标 tval。主性质用 `-verify`，第二阶段用 `-falsify` 对 8 种指令分别找对齐和未对齐实例。16 条 model found 日志对应这 16 个覆盖见证。

[PipelineAlignment](HumaDutPipelineAlignment.v) 从采样状态证明 ROB 与 CSR 异常位均为零，随后用实际跨拍捕获、比较器及使能证明首槽报告的 #25 失败。其 `excluded` 只排除被选中的有效首槽、指定三种 ROB 类型、无其他故障或中断且参考对齐故障位非零的交集。它不排除未采取的条件分支，也没有作为全局假设导入。组合比较未证明从整核复位到该退休事件的路径。

## 重放槽的停顿

仅有 PIPE 且 l2_ok 为假不能推出下一拍不会进入 RDY。反例中 wb_go 置位，引发延迟写回。若发生该转移，dfr 必为真。若初态排除 DCW、RPW、RDY、SPD 四个状态，且没有 l2_ok 和 wb_go，下一拍仍排除这四个状态。再从 PIPE 出发，排除重新分配和 MMIO 选择，且 empty8 为假，下一拍为 EMPTY 或 PIPE。关于 l2_ok 与 wb_go 的前提仍须从上游推出。

[重放选择](HumaDutNpcDeepLdIqRpSelect.v) 证明四个获准端口中不同端口的索引不同，所选 LDQ 项均为 RDY。[装入](HumaDutNpcDeepLdIqRpLaunch.v) 推出下一拍该项是 EMPTY 或 PIPE。[跨拍归纳](HumaDutPipelineRpUnique.v) 所需的停顿条件已由 [常驻槽归纳](HumaDutNpcDeepLdIqRpResident.v) 证明。在正拍、合法轨迹及无原子指令范围内，常驻槽对应项处于 PIPE，且未被 PL12 命中。

运行 `python3.11 scripts/huma_rp_sat.py`。按实际轮转指针的 64 个取值并行验证 lp_rp，日志在 `build/huma-rp-sat/ptr_*.log`。复位后有效槽编号互异。从编号互异的状态出发，下一拍出现重复当且仅当此次未复位且保留项被实际选中。两个四拍覆盖从复位产生重复、以及保留项位于 rdy9 但未产生重复的实例。这里的 rdy9 没有上游约束。[Rocq 充要条件](HumaDutPipelineRpCollision.v) 使用旧槽保留信号和新槽实际接收的地址。

## L1 槽位与 LDQ 写回

运行 `python3.11 scripts/huma_l1_smt.py`。以任意 LDQ 编号和任意模块输入检查实际 lp_l1，结果在 `build/huma-l1-smt/compact.answers`。5 个违反性质的查询为 UNSAT，6 个覆盖均为 SAT。新请求按 ag_acc 紧凑排列，重放在后。只要还有空位，有效重放寄存器即被消费，只有对应项仍处于 PIPE 时才占用槽位。对于所选编号，输出中的新请求数和有效重放数分别与输入被接纳的数量相等。还检查了命中与缺页编码。

模块边界允许同编号的两个新请求、新请求与重放、两个重放，也允许同编号的一个端口报告页故障而另一个不报告。另两个覆盖是失效重放被消费时仍接纳其他重放，以及端口已满时有效重放被阻塞。全核排除冲突仍需上游归纳。

运行 `python3.11 scripts/huma_l1_sat.py` 检查两个相邻采样点，使用实际 lp_l1、lp_l1b、lp_cam 和 lp_l2。四个端口的 dcl_req_valid 逐口等价于下一拍 L2_DCW。PL12 锁存的有效位等于前拍的有效槽与 pipe8 选中位之与，地址、行号和代次与请求端口一致。同编号的两路有效 PL12 必同代次。三项反向覆盖分别找到重复发往缓存、WBD 与 DCW 同编号、其中 WBD 因页故障产生的情况。测试未约束模块输入来自可达的整核状态，未模拟缓存响应延迟。

[PipelineL1Unique.unique](HumaDutPipelineL1Unique.v) 从发射源的三种互斥条件推出 PL12 编号唯一。[PipelineWriteWinner.repeat_mixed](HumaDutPipelineWriteWinner.v) 证明混合写回必然伴随更高编号的同项 PL12 端口，因而可与直接完成重复共用这一结论。

[PipelineOverlap.overlap](HumaDutPipelineOverlap.v) 通过 Rocq 检查全部 64 行的使能、选择器、状态转移和决策位。表中第 0、1 列是 l2_ok、rs_ok，第 17 列是 15 位的 l2_dec_e。第 12–14 位取值 4 表示 DCW。[PipelineWriteMixed.decision](HumaDutPipelineWriteMixed.v) 把行号和两侧总线索引对齐，应用该引理。

## 缓存重试与编号复用

运行 `python3.11 scripts/huma_retry_sat.py >build/huma-retry.log 2>&1`，输出包括恢复轨迹所需的请求地址、编号和控制位。对实际 dcache_s1 和任意低六位编号检查一步转移。某端口下一拍在当前槽或保存槽中持有该编号的非预取包，当且仅当没有复位且当前有相应的新请求、保存包或 retry_issue。

同一次一步检查还固定任意最高位为零的完整请求 ID 和任意 32 位地址。每个加载口下一拍当前槽与保存槽中匹配该二元组的包数，恰好为本拍匹配的新请求、保存包和 retry_issue 的个数之和，复位时为零。计数保留同一端口上两份完全相同的包。此检查从任意状态开始，不要求每拍新请求互异。

两个四拍覆盖从复位开始，只用加载口 0–2，限制新请求编号为 10 位，所有新请求每拍低六位互异，重试忙时该口无新请求，blocked、预取候选及填充请求均为零。分别找到编号 5 被保存、同编号不同代次在两个端口同时有效且均获存储体许可的实例。这些实例尚未经过整核可达性或缓存第二级结果检查。它们说明不能只依赖同拍发射互斥来排除跨拍冲突。

对四路加载定义等待位为 retry_busy 或 retry_issue。SAT 从任意状态验证，当没有填充、最低编号等待口没有新请求且没有被阻塞时，该口下一拍不再等待。若各口均无新请求和阻塞，且没有填充，非零等待数严格下降。相同结论已在 [PipelineRetry](HumaDutPipelineRetry.v) 中由真实电路证明，连续四拍满足条件时所有端口排空。

### 代次与两路写回

运行 `python3.11 scripts/huma_epoch_sat.py >build/huma-epoch.log 2>&1`。联合模型采用实际 dcache_s1、dcache_s2_ld、dcache_resp、lp_ldq_ent 第 5 行、lp_l3 与 lp_wb。缓存读口模拟 way 0 命中，内容取字对齐地址。写缓冲旁路关闭，其他 LDQ 行和 Store 写回为空。phase0 按 RV32 配置固定为 1。发射和页表查询直接给定，按 lp_ldq 的顺序选择最后一个同编号响应的代次，按 lp_core 的直通返回条件连接第 5 行，L2 不同时前递。该行发射后以实际 epoch_nx 驱动下一拍的 DCW 决策。

脚本另对实际第 5 行的代次加法做无初态限制的单步 SAT 检查。在持续上电、有效发射不被冲刷且不同时分配的局部模型中，第 1 拍发射后，第 2 至 16 拍不能发射相同代次。第 17 拍可得到相同代次，见证中第 3、4 拍连续发射。此查询没有约束完整的 AG 和重放来源。[PipelineEpochGap.spacing](HumaDutPipelineEpochGap.v) 已在满足 RV32IM 非原子范围与上电条件的合法流水线轨迹上排除该连续发射。

运行 `python3 scripts/huma_epoch_spacing.py` 用 Z3 逐个检查正间隔。仅保留四位计数加法时，同代次最短间隔为 8 拍。加入发射与分配互斥后为 16 拍，再加入相邻两拍至多一次更新后为 32 拍。间隔 32 拍且更新不按隔拍交替为 UNSAT，间隔 33 拍允许偏离交替为 SAT。前述 58 次查询逐步收紧模型。SAT 只说明计数投影允许该轨迹。[PipelineEpochLaunch.evaluate](HumaDutPipelineEpochLaunch.v) 通过 64 个实际槽的四路地址比较、发射门控和冲刷信号推导更新条件。[PipelineEpochWrap.elapsed](HumaDutPipelineEpochWrap.v) 证明两次同代次来源相隔至少 32 拍，无需假定计数投影成立。

同一脚本再做 15 次查询。相隔两拍的两次发射或两次分配分别由 [EpochRest.skip](HumaDutPipelineEpochRest.v)、[EpochDistinct.allocated](HumaDutPipelineEpochDistinct.v) 排除。此时 32 拍边界仅允许发射与分配轮流出现。实际第 5 行的单步 SAT 查询还排除了未冲刷的 PIPE 直接变为空槽。[EpochNonempty.safe](HumaDutPipelineEpochNonempty.v) 在全部 64 行证明发射后第二拍不可再分配同一行。[EpochFive.window](HumaDutPipelineEpochFive.v) 据此将任意五拍的代次更新次数限制为最多两次。Z3 先对无初态约束的五拍窗口独立检查此性质，再用它加速逐间隔查询。间隔 32 至 39 均为 UNSAT，40 为 SAT。在 40 拍投影中，发射发生于 0、5、…、40，分配发生于 3、8、…、38。尚未断言实际处理器能产生这条轨迹。

在长区间直接统计短间隔时，43 拍查询达到 15 秒超时。改为检查四个相邻采样点的局部不等式后，违反条件为 UNSAT。[EpochRate.weight](HumaDutPipelineEpochRate.v) 在 Rocq 中对相邻两次更新的间隔求和。以两次发射为区间端点，若其间完成 m 周回绕，则间隔加上发射后三拍恰好重新分配的次数至少为 48m。[EpochForty.classify](HumaDutPipelineEpochForty.v) 对异值竞争的非混合分支证明，至少间隔 40m 拍，之前的请求在至少 13m 个不同周期遇到竞争。

在第 0 拍发射、第 1 至 5 拍无更新的投影下，第 43 拍同代次发射为 SAT。分配在第 6、11、…、41 拍，发射在第 8、13、…、43 拍，偏离该序列为 UNSAT。再将一轮回绕压缩成 16 个更新间隔，仅分配后发射允许间隔两拍，其余至少三拍。对总间隔 n 从 43 到 50，发射后三拍重新分配的次数少于 50−n 均为 UNSAT，等于该值均为 SAT。此下界与 [EpochDebit.detail](HumaDutPipelineEpochDebit.v) 的单圈分支一致。前述 91 次查询中，75 次 UNSAT，16 次 SAT。压缩模型未约束缓存响应端口，不能据此断言整机可达。

再把请求时间和端口数一起投影。令 p 为非混合分支的写回拍号。由 [EpochBoot.first](HumaDutPipelineEpochBoot.v) 可知首个请求的时间戳 k 至少为 8。若存在来自 k 之前的其他端口响应，则该请求也满足这个限制，两次同槽发射还需间隔至少三拍。[StoreRound.bound](HumaDutPipelineStoreRound.v) 将此限制与 [EpochRound.required](HumaDutPipelineEpochRound.v) 的计数结合，推出 p 至少为 52。若 p 小于 59，至少有 59−p 次快速重分配满足发射端口与下一拍响应端口相同。Z3 的绝对时间投影对 p 小于 52 和 p 为 52 至 59 的下界及等号分别检查。共计 108 次查询，84 次 UNSAT，24 次 SAT。

先前的八拍实例在清除后一拍重新分配，已由 [最短间隔](HumaDutPipelineWritePause.v) 排除。现用十五拍测试，第一拍复位，第二拍行代次为零。两次分配在第 2、11 拍，第 5、13 拍分别发射访问 0x80000400 和 0x80000040 的 LW，第 6 拍冲刷。未填充的对照组中，第 15 拍不可能同时写回不同值，且能覆盖第 2 口正确写回。另一组在第 5 至 13 拍持续提供 0x80000000 所在行的填充请求，第 13 拍确认完成。保持相同分配、冲刷和请求序列，只将填充的最后有效拍与完成信号同时提前至第 12 或第 11 拍，两组都排除了第 15 拍异值双写回。进一步放开全部填充时序，保持两次请求及冲刷序列不变，第 14 拍 stale 为零时同样排除了第 15 拍异值双写回。这里 stale 指该行有有效响应通过 rs_ok，所选端口命中，且存在另一条命中的返回代次与当前行不同。该项只在所列的两次发射和第 5 行模型中成立。

| 拍 | 有填充的局部轨迹 |
| --- | --- |
| 6–13 | 旧请求在端口 0 重新尝试，编号 5，代次 2 |
| 14 | 端口 0 和 2 都命中，所选代次 4，rs_ok 为真 |
| 15 | 两个有效写回口均使能，目标物理寄存器 7，ROB 编号相同，结果分别为 0x80000400 和 0x80000040 |

运行 `python3.11 scripts/huma_fill_sat.py >build/huma-fill.log 2>&1` 可单独检查填充控制。真实 dcache_s1、dcache_s2_fill 和 dcache_wb 在复位后保持写缓冲计数不超过 8。填充停顿时写缓冲满、没有 AXI 写响应、牺牲行有效且脏、填充占用存储体。同一填充遇到写响应时可以完成并释放存储体。30 拍覆盖以 8 次脏行替换填满缓冲，第 22 拍出现新填充，第 23 至 29 拍连续停顿，第 30 拍收到响应并释放。[写缓冲容量和停顿](HumaDutPipelineFill.v) 及 [MSHR 分配与释放后有效位互斥](HumaDutPipelineMshrAlloc.v) 已用 Rocq 证明。两组测试中的 `-falsify` 用于存在性检查，日志中相应的 `model found: FAIL!` 是预期的覆盖轨迹。

两项测试分别约束缓存读数和替换快照。尚未在同一整核轨迹上建立分派、页表、缓存数组、MSHR 和总线返回历史的一致性，也未证明架构状态出现差异。这里的外部输入只用于模型筛选，没有加入 Rocq 假设。

### 冲刷后重试的四组对照

同一脚本另外运行四组 `+wrap` 对照。在下表的每个场景中，将中间的额外分配与冲刷次数设为 14，新旧 ID 从 0x85、0x105 变成 0x85、0x85。四组的响应有效位、写回使能、目标和写回数据分别与原表一致。测试台逐组检查新旧 ID 和数据，详见 [LDQ-WRAP](MISMATCHES.md#ldq-wrap)。

运行 `bash scripts/huma_retry_test.sh`。测试台 `verification/tests/huma_retry_tb.sv` 使用真实 lp_core、dcache、MSHR、写回 FIFO 和重试通路。通过缓存端口写入测试数据，构造脏行替换填满八项写回 FIFO，不强制修改内部状态。旧请求发出时 0x80000000 的填充占用 bank 0，下一拍冲刷。重新分配槽 0 到 5 后，第二口发出新请求。旧、新请求编号为 0x85 和 0x105，行号都是 5，代次分别为 2 和 4。

| 第一口 | AXI 写响应 | wb_valid 和 wb_dest_en | ROB 5、物理寄存器 7 的写回值 |
|---|---|---|---|
| DTLB 未命中 | 与新请求同拍 | 0011 | 80000400、80000040 |
| DTLB 未命中 | 冲刷后提前返回 | 0010 | 80000040 |
| MMIO | 与新请求同拍 | 0011 | 80000400、80000040 |
| MMIO | 冲刷后提前返回 | 0010 | 80000040 |

数据为十六进制。测试台驱动派发、AG、ROB、DTLB 和 AXI 对端，预置数据的写入直接走缓存端口。结果覆盖了局部双写回，整核前端、总线与退休路径仍需验证。

[写缓冲与实际互连的对照](WB_HOLD.md) 另行检查写响应等待期间的独立读命中。此实验和加载流水线测试使用不同边界，尚未合成单条整核轨迹。

## Store 载荷与选通

运行 `python3.11 scripts/huma_store_sat.py`。3 条 SAT 验证和 4 条非空覆盖通过。测试广播同一组符号队列输入至各槽，队列数据与参考源值独立。在自然对齐且功能码低位匹配时，比较写地址、位宽、掩码和字节选通。载荷比较通过等价于两值低 8、16 或 32 位相同。SB 和 SH 均覆盖了高位不同的情况。还检查了功能码低两位为 3 时虽解码为 32 位却无字节选通的实例。这个测试没有建立实际队列归属或数据来源不变式。

## Sv32 组合比较

运行 `python3.11 scripts/huma_sv32_smt.py`。结果在 `build/huma-sv32-smt/sv32.answers`，覆盖用例在同目录的 `cover.traces`。两个组合脚本共用 [Yosys 导出与并行求解](../scripts/huma_smt_comb.py)。[Sv32 脚本](../scripts/huma_sv32_smt.py) 直接实例化原版 ptw_walk_pte 和 RiscvTrans，调用 tlb_mmu_pkg 的 effective_priv、perm_ok 和 compose_paddr。解析器会提示未调用的 Sv39 地址规范检查把 32 位值右移 38 位，所测路径不使用该函数。

取指 PC 四字节对齐，数据虚拟地址任意，指令为 LB、LBU、LH、LHU、LW、SB、SH 或 SW，偏移为任意 12 位有符号数。基址由虚拟地址减去符号扩展后的偏移得到，按 32 位回绕，I 型和 S 型分别编码。satp.MODE 为 1，当前及数据有效模式取 U、S 或 M。mstatus、medeleg、mtvec、stvec、访存数据、x3 原值和两侧各两级 PTE 自由，未接入的中断与外部故障输入均为零。两级数据按端口独立给定，没有约束同址读返回同值。实验仅比较组合输出，未验证 PTW 仲裁、存储器一致性、旧 TLB 命中或 LSU 退休路径。

19 个违反性质的查询均为 UNSAT。取指页故障 12 优先，其次是地址未对齐（Load 4，Store 6），最后是数据页故障（Load 13，Store 15）。取指故障时 tval 为 PC，另两种为虚拟数据地址。按当前模式和委托位检查目标模式及对应的 epc、cause、tval。陷入时 nextPC 等于相应 tvec 的基地址，成功时为 PC + 4，特权级保持。两种情形均检查 MIE、MPIE、MPP、SIE、SPIE、SPP，包括非目标侧的保持。另核对参考异常、读写使能、取指地址、访存地址、位宽及有效写载荷、两侧页表读取使能与地址，再检查 DUT 分类和权限与参考的差异、成功访问的物理地址和读写使能差异。成功 Load 按 VA 低两位选择返回字中的字节，再按指令符号扩展或零扩展到 x3。对同一返回字，另以 DUT 的 lsu_pkg::extract_data 核对五种成功 Load 的 x3 值。另检查前递或 MMIO 数据按 VA 低两位左移后再提取，与在零偏移直接提取结果相同，范围限于合法且对齐的加载。这两项检查均未证明返回字的来源。异常和 Store 保持 x3。24 个覆盖查询均为 SAT，包括负偏移读取和正偏移写入分别跨过 32 位地址边界、向量模式下 S 和 M 的同步异常、委托到 S、M 态 MPRV 写故障不下委托、取指与未对齐优先、次级页表故障、 4 MiB、4 KiB、M 态取指且数据翻译、取指拒绝、读写拒绝、SUM、MXR 读取只执行页、D 位为零的加载、高字节负数符号扩展、高半字零扩展，以及取指和数据侧各自的非叶保留位和高 PPN 差异。

对每一侧，若实际启用翻译、DUT 判定可访问，并且下列任一条件成立，则该侧多允许一次访问。反向的蕴含也通过了检查。

- 根 PTE 的位 31 或 30 非零。
- DUT 将根项作为指针，且该指针的 U、A、D 中有一位置位，或下一级 PTE 的位 31、30 中有一位置位。

对本实验的对齐 Load 和 Store，DUT 两侧都允许且至少一侧多允许时，按两侧许可合成的访问使能与参考对应读写使能不同，反之亦然。不能把这条局部判据直接当作整核假设。

[Rocq 取指判定](HumaDutPipelineFetchReport.v) 与 [Store 判定](HumaDutPipelineSv32Store.v) 的 translated 定理在启用翻译及模式匹配时，把参考许可化为 DUT 页表判定成功且所用 PTE 满足 supported。地址未对齐时参考写使能关闭，数据页表读请求也关闭。

## Load IQ 取消与再次唤醒

```sh
python3 scripts/huma_load_busy_smt.py
python3.11 scripts/huma_load_busy_sat.py
```

Z3 对六路 one-hot 入队和单行等待位递推做 11 个检查（6 UNSAT、5 SAT），包括 1、2、4、8、16 步的后缀性质。若某拍已阻塞而最终等待位为零，阻塞拍至最终状态前必须有唤醒。取消与唤醒可以同拍，要求严格晚于取消会丢掉有效轨迹。

Pyosys 直接读取 RV32 的 `isu_iq_store.sv`。复位后从分派口 5 写入 64 行中的第 5 行，第 3 拍取消，固定无冲刷、无发射清除和无再次入队。两次验证分别排除取消当拍 ready，以及没有后续或同拍唤醒却在第 8 拍 ready。两次预期反例分别见证同拍唤醒后第 4 或第 8 拍可 ready。这里观察的是队列就绪，未要求下游选中。

[Rocq 的 recover](HumaDutPipelineLoadBusySuffix.v) 对任意行、任意驻留长度使用实际选中和发射证据。由分派到发射期间条目保持、持续运行、真实等待位和标签选择电路推出后缀唤醒。通用引理 `suffix` 只依赖等待位递推，可复用到同结构的源操作数。上述求解结果均未作为证明假设。

## 双返回的驻留时间与写回值

下列两个命令复用前述 LDQ 第 5 行与 D-cache 联合模型。每组包括选择器检查、一个排除检查及一个预期反例。

```sh
python3.11 scripts/huma_epoch_sat.py --residency
python3.11 scripts/huma_epoch_sat.py --equal-byte
```

- 在固定第 5、13 拍发射的 LW 实例中，若第 6 至 13 拍有任一拍端口 0 的 retry_busy 和 retry_issue 均为零，无法得到第 15 拍双路异值。填充持续到第 13 拍时，第 6 至 13 拍连续等待而第 14 拍不再等待，仍可得到异值写回。第 9 拍连续等待不能作为必要条件。
- LBU 对照将第二个地址改为 0x80000100。第 14 拍出现 stale，返回字为 0x80000400 和 0x80000100，grant5 为 0101。第 15 拍两端口写使能均有效，提取低字节后写回均为零。此例保留在 [LoadEqual.equal](HumaDutPipelineLoadEqual.v) 允许的同值情形中。
- [StoreResidency.necessary](HumaDutPipelineStoreResidency.v) 在实际 Rocq 轨迹中证明同一端口从 kill 拍起连续八拍持有对应槽的等待请求，并追踪该槽首次重新分配和双返回。这里的时间约束是相对间隔。局部模型的外部驱动未复现整核启动阶段。

### 同代次回绕与缓存重试

运行 `python3.11 scripts/huma_epoch_service.py` 可重做 8 个 Z3 查询和 2 个 Yosys SAT 检查。记 k 为两次请求中较早的一次进入缓存的拍号，r 为较晚的一次，p 为双路写回拍号。以下是 [EpochService.necessary](HumaDutPipelineEpochService.v) 使用的两条路径。表中 p 下界由 r+1 得到，适用于同代次回绕。

| 路径 | k 下界 | r−k 下界 | p 下界 | 端口连续 pending | 争用拍数下界 |
|---|---:|---:|---:|---:|---:|
| 此前还有一次回绕 | 48 | 40 | 89 | 40 | 前 39 拍中 13 拍 |
| 停滞路径 | 8 | 43 | 52 | 43 | 前 42 拍中 14 拍 |

Z3 的等号可满足性仅针对整数时序与滑窗模型。满足计数下界仍可能出现连续三拍没有争用，所以检测器保留每个滑窗。实际 dcache_s1 复位后第 2 拍只发一次端口 0 的 0x80000000 请求。保持第 0 行填充且 s2_fill_valid 为低，第 3 至 45 拍连续 pending。只将第 44 拍的 fr_valid 置低即可令第 45 拍 pending 为低。测试未连接上游填充队列，无法推出整机能连续阻塞 43 拍，也无法用局部端口优先级排除长等待。

[EpochScan.locate](HumaDutPipelineEpochScan.v) 在有限前缀内先检查 sent、状态 9 和扩展后数据冲突。若发生同代次回绕，found 证明扫描能找到两个不同端口和不同银行，且在各自请求进入后直到返回前，每拍在重试寄存器或在途槽中都能找到相应 LDQ 编号、物理地址与四位标签。scan 为真单独不能推出回绕。[MemoryEvidence.translated](HumaDutPipelineMemoryEvidence.v) 保留原有翻译与实际响应数据条件，结论为存在上述历史异值证据或退休拍 71 项检查等价于相应访存报告安全且无 SEIP 偏差。历史异值可能与当前指令无关，未将其加入假设。

## Load 就绪的状态入口

在生成 RV32 RTL 后运行 `python3.11 scripts/huma_load_seen_sat.py`。脚本在构建目录给单行 `lp_ldq_ent` 加观测端口，状态和输入自由，逐个检查七条单步命题。前三条用 `-falsify` 回归反例，后四条用 `-verify` 检查强化后的结论。

- 只跟踪 WBP 会漏掉 SPD 释放。无条件排除清零和唤醒无数据也会失败，单行允许同时分配与唤醒，外部 l2w 总线可以任取。
- WB3 的来源限于原状态保持、缓存命中和 L2_WBD。将 WBP、WB3、SPD 合并，若写回只来自这组状态或 MMIO 响应，首次进入该组只能来自 MMIO、缓存命中、回放唤醒写回或 L2_WBD。
- 在本地 lp_wk 路径上，进入 WBP 时的唤醒写回携带数据。若未重新分配，进入这组状态时没有 kill 或 rp_pick。

这些结论用于筛选 Rocq 证明分支。单行反例没有证明整机可达性，未据此增加 mismatch 或假设。

## 跨缓存行的顺序 PC

运行 `bash scripts/huma_seq_line.sh`。Z3 对 RV32 字槽的位向量模型检查了单字和整行响应，含 32 位地址回绕。最后一个有效槽的 PC 在 64 字节行内偏移超过 60 时，顺序取指地址向下截到下一行行首，其余情况下等于 PC+4。Verilator 连接实际的 `icache_resp` 和 `sequential_next_pc`，遍历两种响应、两段基址及所有低六位，256 组均与判据一致。

## Zicsr 写入掩码

运行 `z3 scripts/huma_csr_masks.smt2`。前四次 UNSAT 分别检查 MEDELEG、MTVEC、MEPC、SEPC 的局部写入等价条件。随后 SAT 给出旧 SEPC 限制过强的一个例子。旧值为 2，CSRRS 源为 4，读口保留 bit 1 时两端都写入 6。最后两次 UNSAT 检查 MSTATUS 和 SSTATUS 差异掩码之外没有变化。模型使用已对齐的两端操作数和 32 位写口表达式，未检查复位可达性。端口接线与操作数对齐由 [Rocq 退休证明](HumaDutPipelineZicsrRetire.v) 的依赖模块验证。
