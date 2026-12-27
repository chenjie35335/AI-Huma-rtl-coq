# Sv32 页表读取与提交槽

`verification/rtl/huma_walk_response.svh` 在 `phase0` 采样真实 PTW 的授权地址。命中响应由 `ptw_walk_engine.event_hit` 匹配请求 ID。遇到下一级指针时保存根记录，直到叶项或错误发布。与授权同拍返回时直接使用组合地址。取消和清空优先于发布。每个客户的响应寄存器独立保留 L1 和 L0 的有效位、物理地址、原始数据。

`huma_walk_fetch.svh` 与 `huma_walk.svh` 用 `u_store.write_en` 和 `repl_q` 写入对应 TLB 项的历史。读时复用实际 `match_first`，保留全局页、ASID、重叠页和低索引优先级。同拍回填或直接消费 PTW 响应时旁路。失效依赖原 TLB 的有效位，普通流水清空允许保留有效回填。真实表项的 PTE 记录可以早于最近一次写 SATP，在新根下不会重新计算或伪造地址。

- 取指项由 `huma_fetch.svh` 随取指组通过指令 FIFO、前后端 FIFO、暂停寄存器和 FTQ。退休时选择该槽的 FTQ 条目。Checker 的 4、5 号 PTE 端口分别取 L1、L0。
- 数据项在 `tl_l` 或 `tl_s` 指示命中或页故障时，经 LDQ 或 STQ 定位 ROB。ROB 重新分配先清除历史，提交时再核对环绕位。该路径不依赖退休时 TLB 或 LDQ 是否仍包含原记录。Checker 的 1、2 号端口分别取 L1、L0。两个 L2 端口均为零。
- 直接运行 `scripts/huma_walk_test.sh` 使用 Verilator 检查真实 PTW、ITLB 与取指前的历史读口，覆盖重发、旧 ID、取消、两级走访、缓存命中、4 MiB 页、SFENCE、重填、取指权限失败和无效 PTE。该测试自行驱动授权和返回，不覆盖整个核的退休时序。

## 证明边界

`HumaWalkChecker.walk_guarded` 在实际生成的 `items_8` 中取出五条控制线赋值，证明 `monitor_446` 的第 2 到 9 条使能和地址断言。L1 只需匹配 VPN 上十位，L0 才要求下十位匹配。因此 4 MiB 页可被同一大页内的其他虚址命中。参考端要求非叶 U/A/D 清零且页号落在 32 位总线内。DUT 可能额外走访，原 checker 对参考端未发出的请求没有有效性断言。

`HumaWalkHistory.WalkHistory.replay` 对任意槽写入、保持、清空序列证明历史和标签同步。条件包括实际写入的是该翻译对应记录，以及指针产生的下一层记录不会被标为大页。`selected_mapping` 区分直接旁路、同拍回填与缓存命中。对全局页或切换 SATP 后继续命中的情况，原根与新根的低二十位一致仍是独立前提，ASID 匹配无法推出这点。

`HumaWalkPte.checked_walk` 进一步使用 VerilRocq 生成的 PTW 分类器一步语义推导指针和总线页号，并在 checker 的 `generated_sample` 上得到对应的 `passed_at`。仍需从整个电路的可达历史证明有效标签和响应的关联、PTW 授权及原始数据到提交的传递、参考模型的请求公式、控制线稳定性。这里没有证明所有可达状态的 Sv32 精化。

## 整机 ITLB 与 PTW

[PtwItlb.records](HumaDutPtwNextItlb.v) 覆盖直接响应与 64 项 ITLB 命中。通过取指队列和最近的选择器，将提交使用的记录追溯到有效的 PTW 响应。仍要求存在匹配查询历史、SATP 和 VPN 对应、数据侧记录及取指结果对应。

[PtwResult.response_spec](HumaDutPtwNextResult.v) 在 I 或 D 通道响应有效时，证明最终 PTE 无效对应故障及清零的页号、权限和层级，叶项对应 PTE 的 29–10 位页号、7–0 位权限及实际层级。[PtwFetch.result](HumaDutPtwNextFetch.v) 进一步在有效模式匹配时证明取指故障引脚与最终页项分类和访问权限检查一致。上层指针约束、缓存标签匹配及完整退休路径仍需单独验证。

[PtwLanes.response](HumaDutPtwNextLanes.v) 对四路 load 和三路 store 的 DTLB 响应，在 PTW 数据响应有效且有效级匹配时，证明各路故障位等于最后一级 PTE 结构检查和对应访问的权限检查。[PtwPage.result](HumaDutPtwNextPage.v) 核对取指大页和小页的地址拼接，仍需要 FTQ 页号和故障对应条件。

### 取指权限与参考页表判断

[PtwIwalk.records](HumaDutPtwNextIwalk.v) 将取指侧的页表结果连接到实际 ITLB 权限判断。[PtwRefRecords.records](HumaDutPtwNextRefRecords.v) 进一步利用[参考网表的有效性判断](HumaDutPtwNextRefResult.v)，从两级 PTE、权限和可表示性推导参考取指翻译的成功位。成功的物理地址需要能用 32 位表示。页表路径仍需满足指针保留位、取指记录来源与模式对应等条件，数据侧仍要求独立的历史条件。入口为 [Refinement.translation](HumaDutRefinement.v)。

## 退休端的翻译来源

[PtwLineRecords](HumaDutPtwNextLineRecords.v) 对指令侧允许 PTW 直回或 ITLB 记录，命中时追溯最近一次填充并检查期间未被清除。[PtwDrecords](HumaDutPtwNextDrecords.v) 对数据侧从退休槽追溯到 128 项记录中的最近一次写入，区分 4 个 Load 端口和 3 个 Store 端口。

[PtwDCached](HumaDutPtwNextDCached.v) 进一步覆盖 DTLB 的 64 项缓存及旁路。每项 130 位，证明沿替换写口和各端口的优先匹配读取回溯到填充记录。此路径仍要求有效请求对应的记录来源、命中或旁路控制、PTW 响应就绪及地址空间和虚拟页标签相符。它为 `Refinement.translation_records` 提供另一种充分条件。

[PtwDReady](HumaDutPtwNextDReady.v) 从实际使用的翻译通路反推 271556 上的 PTW 响应就绪，替代直接要求就绪的条件。其他数据端口来源和标签条件仍保留。[FaultPage.accepted](HumaDutFaultPage.v) 在翻译记录成立时，把参考取指是否成功与 DUT FTQ 故障位相连。


## 退休记录的有效位

[PipelineDrobNonzero.origin](HumaDutPipelineDrobNonzero.v) 从非零的退休数据记录追溯至 128 项 ROB 中对应项的最后写入。复位拍清空所有项，写入拍严格晚于复位拍。
[PipelineDportNonzero.packet](HumaDutPipelineDportNonzero.v) 覆盖四个 Load 和三个 Store 写入端口。非零输出要求端口使能，旁路直接使用 PTW 响应，缓存路径则先从优先选择器反推命中项，再从 64 项 DTLB 的有效位追溯到最近回填。
[PipelineDataPacket.packet](HumaDutPipelineDataPacket.v) 由此得到 PTW 响应中的有效位和地址关系。普通访存的翻译权限成立时，记录必非零。

[PipelineFetchValidBits.linked](HumaDutPipelineFetchValidBits.v) 通过 64 项 ITLB 回填历史证明取指记录与 PTW 响应之间的字段对应关系。
[PipelinePacketTail](HumaDutPipelinePacketTail.v) 将两侧结论接入普通退休和同步异常。[PipelineFetchResponse.nonzero](HumaDutPipelineFetchResponse.v) 已排除取指页故障对应全零记录，[PipelineSyncPacket.nonzero](HumaDutPipelineSyncPacket.v) 已证明数据页故障时退休数据记录非零。数据侧的地址对应仍需证明。

[PipelineFetchVpn.same](HumaDutPipelineFetchVpn.v) 从复位归纳证明，取指响应有效时 walk 寄存器中的 VPN 与 PTW 保存的 20 位 VPN 一致。等待仲裁、正在执行、响应有效这三个状态互斥，取消和复位会清除占用。请求发出后，直至消费或取消，walk 的 active、req_sent 和 VPN 保持不变。

[PipelineVpnChild.reduce](HumaDutPipelineVpnChild.v) 利用 ITLB 命中项的页级及 VPN 历史证明根表索引和下级访问地址。[PipelineFetchRoot](HumaDutPipelineFetchRoot.v) 把普通退休和同步异常的取指地址条件缩为翻译检查开启时，记录的根地址除以 4096 等于当前 satp.PPN 的低 20 位。切换根表时的 #7 反例见 [MISMATCHES](MISMATCHES.md)。页表项支持范围仍为独立条件。

[PipelineDataIndices.indices](HumaDutPipelineDataIndices.v) 从 DROB 最后写入反推真实请求，合并四个加载端口和三个存储端口的缓存命中与直接转发。根表索引对应 VPN1，实际下钻时下级索引对应 VPN0。[PipelineTranslationTail.regular](HumaDutPipelineTranslationTail.v) 将普通退休的索引核对限制到跨拍物理寄存器写回冲突可能改变 VPN 的情况。同步故障仍需证明端口虚拟地址与退休诊断地址一致。页表根、物理页号高位和指针保留位差异见 [MISMATCHES](MISMATCHES.md)。
