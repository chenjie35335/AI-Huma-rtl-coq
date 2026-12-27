# RV32 页表项与权限

在仓库根目录执行 `scripts/huma_ptw.sh`。若只复检现有生成文件和证明，使用 `scripts/huma_ptw.sh --proof-only`。依赖包括 `scripts/huma_rocqlib.sh` 的 VerilRocq 库。重新生成还需要 Yosys、pyslang 12.1.0 和相邻的 verilrocq-lab，可通过 `YOSYS`、`PYTHON`、`VERILROCQ_LAB` 指定可执行文件或目录。
如果没有设置 `YOSYS` 且找不到命令行版 Yosys，生成器通过 Pyosys 执行相同的 SAT 等价检查。

- `scripts/huma_rv32.sh` 准备并核对归档分支。生成器从 `build/rv32/rtl/memsys/ptw_walk/ptw_walk_pte.sv` 获取分类器，用 pyslang 读取 RV32 包参数。Yosys SAT 比较参数展开后和压缩对齐循环后的所有输出。VerilRocq 转换压缩版。转换器的标识符反查参数 `x` 会遮蔽同名执行位，脚本将该形参重命名为 `vid_key`。
- `Access/` 来自 `backend/tlb_mmu/tlb_mmu_pkg.sv` 的 `perm_ok`，命中路径和 PTW 回填路径都调用它。脚本替换常量，将函数体移到组合块中，再由 VerilRocq 转换。源文件提取、Pyslang 和转换器属于可信边界。
- `proof/HumaPtw.v` 证明原生 `generated_cycle` 对所有 32 位页表项、两个层级和规定的输入表示均有唯一解，覆盖 fault、pointer、leaf、PPN 和 perm。对齐检测只作用于顶层叶项。输入采用按端口顺序的两态 HMap，内部寄存器为空。
- `proof/HumaPtwAccess.v` 证明有效权限级为 U、S 时的取指、加载、存储，涵盖 SUM、MXR，以及 A 未置位或写入时 D 未置位导致失败的策略。M 模式直通和 MPRV 有效权限级选择在这个函数外。
- `proof/HumaPtwLeaf.v` 的 `sv32_leaf_permissions` 使用同一叶项低八位连接两个原生求值结果。当前范围不含 PTW 请求地址、访存时序、TLB 一致性和提交异常传播。

## 规格差异

| 生成电路反例 | 观察 | 对应定理的条件 |
| --- | --- | --- |
| `reserved_pointer_witness`，顶层 `0x00000011` | 非叶 U=1，DUT 仍报告指针。非叶 A、D 也未检查。 | 仅对实际接受的指针要求 U、A、D 为零。所有叶项均独立于该条件。 |
| `ppn_truncation_witness`，底层 `0x40000043` | Sv32 页号为 0x100000，DUT 的 32 位物理地址接口只保留低 20 位页号，输出 0。 | 全页号对应限定在 32 位物理地址范围。无条件定理仍覆盖截断行为。 |
