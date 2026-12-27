# χRVFormal 的 Huma RV32 配置

上游为 [iscas-tis/riscv-spec-core](https://github.com/iscas-tis/riscv-spec-core/tree/387e40a7c04a5a82db299235b5102fbceba3831a)。
2026-12-26 通过 `git ls-remote` 核对 `refs/heads/nut-proof`，得到
`387e40a7c04a5a82db299235b5102fbceba3831a`。
`scripts/huma_reference.sh` 从该提交的归档生成源码，应用本目录的
`sv32.patch`，加入 `EmitHuma.scala` 后编译。工作区中的未提交修改不会进入归档。
有本地 sbt 编译依赖缓存时，可直接调用 Scala 2.12.17 和 Chisel 3.6.0。
也可以用 sbt 1.8.2 构建。从仓库根目录运行以下命令。

```sh
CHIRVFORMAL=/path/to/riscv-spec-core scripts/huma_reference.sh --check-remote
verilator --lint-only --assert -DSYNTHESIS -Wno-fatal --top-module CheckerWithAction verification/reference/CheckerWithAction.sv
python3 verification/reference/test_sv32.py
```

省略 `--check-remote` 可离线使用指定提交。脚本检查断言数量并打印生成文件的 SHA-256。
本机的参考结果为 `bdb5cff483536a8abaebc4f91ba4981f7e1aa9d52dd3a966a5117581280edcec`。
Verilator 5.028 对上游 DIVS 运算的两个 32 位操作数扩展到 33 位给出 WIDTHEXPAND 警告。

## 检查边界

`CheckerWithAction` 的 `enableReg=false`，同一笔报告携带指令、前态源操作数、前后特权状态、访存、异常、中断及下一 PC。
`io_instCommit_valid` 在中断或异常进入时也须有效，`io_instCommit_excp` 在两种情况下都置位。
`io_mem_read_data` 是包含目标字节的对齐 32 位字，写入数据从低位开始，宽度以位为单位。
`io_irqLines` 是硬件中断线，软件待决位由前态 CSR 提供。
`io_fetchPA_valid` 表示翻译可用，外部指令访问故障通过取指半字的 fault 报告。
取指或数据地址翻译需要的 PTE 包括导致页故障的条目。无论 DUT 是否命中 TLB，报告方都需要重建该指令的页表观察。

原版 RV32 拒绝写入 SATP.MODE=1，页表遍历只实现了 Sv39。补丁增加 RV32 下的 Svade 两级遍历及 SATP 模式支持，
复用上游 `LegalAddrStep5`、MPRV、异常优先级、委托和状态更新。
物理地址采用此 DUT 的 32 位平台约定，根地址只取 SATP.PPN[19:0]，
补丁对 PTE[31:30] 非零的访问报告页故障。DUT 的 `ptw_walk_pte.sv` 直接取 PTE[29:10]，会将超范围物理页别名到低地址。
此处属于平台策略差异，见 [PTW 反例](../ptw/README.md)。
这一约定不覆盖具有完整 34 位物理地址的系统。Svade 下不会自动更新 A/D 位，
A=0 或写访问 D=0 触发页故障。未启用 RV64 专属的 PMP 平台配置和硬件 PTE 写报告。
上游 `Checker.scala` 未修改。`SYNTHESIS` 仅关闭生成的打印，保留 71 个断言。

| io_tlb 槽 | 访问 |
|---|---|
| 0、3 | 未使用的 L2 |
| 1、2 | 数据 L1、L0 |
| 4、5 | 取指 L1、L0 |

`test_sv32.py` 用 Icarus Verilog 实例化本文件内的 `RiscvTrans`，直接核对 33 个输入案例的预期输出，
包括查询地址、页大小、权限、故障码、EPC、TVAL、向量入口和中断优先级。
这些是针对参考模型的回归用例。DUT 接线正确性、页表观察的来源及检查器断言仍需单独证明。

## 已知差异

本次选用的 `rv32-legacy` 在 `build/rv32/rtl/backend/csr/csr_regfile.sv` 中用
`(XLEN_BITS == 32)` 使 `satp_wr_ok` 恒成立，支持全部 RV32 ASID。
`main` 上的四位模式门控用于 RV64，不能据此推断 RV32 会拒绝 ASID 高位非零的写入。
SATP 比较及其他 CSR 差异见 [CSR 验证记录](../../proof/HumaCsr.md)。
