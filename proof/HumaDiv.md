# RV32M 除法单元的证明范围

`HumaDiv.v` 的 `Divider.division_refines` 对所有 32 位输入证明 32 步恢复除法符合以 `Z.quot`、`Z.rem` 和 32 位取模定义的商余规范。结果对的顺序为余数、商。除零返回被除数和全 1，最小有符号整数除以 −1 返回 0 和 0x80000000。

`HumaDivStep.v` 对 `verification/dut/Divider` 中实际生成的 `div_step` 组合电路求值。`NativeDivision.active_edges_refine` 将每拍两次求值串联，证明从绝对值初始化出发，16 个有效时钟沿后的结果存在且唯一，符号修正后等于商余规范。

`HumaDivControl.v` 手工提取 `exu_iter_ctl`、`div_core` 和 `div_unit` 的 RV32 控制转移 `trans`，其中 `is_word=0`，`cancel` 表示冲刷条件命中。每个有效时钟沿使用上面的两次电路求值。从空闲状态开始，在输入操作数为 32 位且逐拍满足转移关系的条件下，`DivControl.completed` 证明每次完成时，ROB 索引、物理寄存器号、写使能和结果与最近接收的请求一致。证明允许任意复位、取消和结果等待。`DivControl.complete_at` 证明请求接收后，若无复位及取消，则前 16 拍中恰在第 16 拍完成。

尚需形式化核对外层 RTL 到 `trans` 的投影、符号处理、发射与提交路径，以及数学规范到 `RiscvTrans` 的对应关系。这些局部定理没有证明整核提交断言。

## 复现

在项目根目录准备好 Rocq 9 和 VerilRocq 依赖后运行以下命令。最后一条命令会检查整个项目。

```sh
scripts/huma_rv32.sh
scripts/huma_div.sh
scripts/huma_div_test.sh
scripts/huma_prove.sh validate
```

生成脚本检查位宽和延迟配置，将 `div_step.sv` 的包常量 `XLEN_BITS` 展开为 32 后转换。仿真使用原始 RV32 配置的 `div_unit` 和 M 模式的 `RiscvTrans`，未接参考输入按 Verilator 零初始化处理。四条指令各有 64 组边界组合及 1024 组随机输入，共 4352 组比较通过，另检查全冲刷。测试覆盖完成时序、等待期间的数据和标签保持、参考写回及下一状态 x3。

## 整机网表上的补充证明

[ExDivMode.full_width](HumaDutExDivMode.v) 从初始复位和 1,448 个位依赖证明两套除法器不会执行 RV64 字操作。`python3 scripts/huma_div_check.py --emit` 用于再生成搜索提示，Rocq 核对网表中的实际表达式并证明归纳步。

[ExDivAgreement.writeback](HumaDutExDivAgreement.v) 从真实完成信号反推最近的请求、目标标签、仲裁和数学商余值。许可且目标有效时结果属于写回候选集合。输入对应时 DIV、DIVU、REM、REMU 均与参考选择值相同，包含除零与溢出。仍需证明退休、操作数、物理标签及写回选择的对应。
