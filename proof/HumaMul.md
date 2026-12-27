# RV32M 乘法

`scripts/huma_mul.py` 读取 `build/rv32/rtl/backend/exu_fu/mul_core.sv`，核实包参数 `XLEN_BITS=32` 后替换该常量。生成结果保存在 `verification/checker/mul_core_*.v`。遵循 VerilRocq 原生单模块的命名空间，只将局部 notation 直接嵌入两个文件。

`HumaMul.mul_core_exact` 对 4 种操作和任意两个 32 位操作数，证明生成电路输入合法、有定义的样本存在，并且每个成功样本都输出无限精度整数规格对应的结果。另有 `cycle_exact` 证明原生 LFP 的解唯一。RV32 不含 MULW，输入 `is_word` 固定为零。规格对负乘积使用向下取整除法，对应高半部位选。

`HumaMulReference.mul_core_reference` 用生成的 `RiscvTrans_Circuit.items_194/196/197` 中的连续赋值证明 MUL、MULH、MULHSU、MULHU 的候选位段与 DUT 的结果一致。MULHSU 的参考结果从 65 位截为 64 位后再取高 32 位。前提是这些赋值已稳定，并且参考端各操作数选择器输出对应的输入值。仍需把选择条件、指令身份、乘法流水线的接受与冲刷、PRF 写入及退休归属接到完整轨迹，并证明最终参考 rd 选择该候选。

在项目根目录运行以下命令。最后的测试实例化原始 RV32 `mul_core` 和生成的 `RiscvTrans`，逐项与整数计算比对。每个操作包含 144 个边界组合和 1024 个固定种子输入，采用 x1、x2 为源，x3 为目的，并检查读端口使能、写回、下一寄存器值、下一 PC、无异常及无数据访存。

```sh
scripts/huma_rv32.sh
PYTHONPATH=build/huma_deps python3.11 scripts/huma_mul.py
scripts/huma_prove.sh validate
python3 scripts/huma_mul_test.py
```

## 整机网表上的补充证明

[ExMulExecute.trace0 和 trace2](HumaDutExMulExecute.v) 从两拍发射与执行历史推出完成位、乘积和标签。前提包括发射有效、乘法编码、非字操作、执行槽空和相应周期无冲刷。接入退休还需追踪源操作数、写回选择与目标生命周期。

[ExMulGpr.trace0/trace2](HumaDutExMulGpr.v) 已在发射、指令和操作数对应、执行槽空、无相关冲刷、目标标签保持及写回唯一性等前提下贯通两路乘法至整机 69 和 70 号断言。[ExMulControl.writeback](HumaDutExMulControl.v) 覆盖 67–70，还需 ROB 写许可与正常状态对应且目的编号正确。该路径未将乘积与参考值相等设为前提。
