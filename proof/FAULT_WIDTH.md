# 数据页故障与访存编码

在仓库根目录运行。若已有本版 `RootSoc` 仿真器，可以跳过第一行。

```sh
bash scripts/huma_root_soc.sh
python3 scripts/huma_fault_width_soc.py
```

每项测试从复位启动，先设置 `satp=0x80000001`，再写 `mstatus=0x00020800`，以 M 模式执行、使用 S 模式数据权限。PC 0x18 处，加载访问只执行叶项 0xc9，存储访问只读叶项 0xc3。普通访存使用 x0 为基址，偏移为 0x100 或增加 1 至 3 字节。LR.W 使用地址 0。脚本检查实际提交的指令、同步异常标志、特权级和每一处断言失败的时刻。日志写入 `build/huma-root-soc/faultwidth_*.log`。

| 指令 | 用例数 | 观察到的 CheckerWithAction 差异 |
| --- | ---: | --- |
| 对齐 LB、LH、LW、LBU、LHU、SB、SH、SW | 8 | 未发现 |
| 加载 funct3 为 3、6、7，存储 funct3 为 3 至 7 | 8 | #40 mcause 和 #41 mtval |
| LH、LHU、SH 偏移 0x101，LW、SW 偏移 0x101 至 0x103 | 9 | #40 mcause |
| 0x1000252f，LR.W x10,(x0) | 1 | #40 mcause |

这次运行中每项同步异常出现两次。首次出错时刻为存储 1755、加载和 LR.W 1775。编号从 0 开始。仿真检测了相等性，未直接采样两个 CSR 的具体数值。

在所用 RV32 RTL 的 `backend/idu/idu_ctrl_decode.sv` 中，CLS_LOAD 和 CLS_STORE 根据 opcode 分类，保留的 funct3 仍走访存路径。`PipelineSyncOpcode.encoded` 用真实 ROB 第 13、14 位的更新链区分两类数据页故障。在合法轨迹、指定退休事件、rv32im 和同步异常条件下，tag 16 要求 opcode 为 35，tag 32 要求 opcode 为 3 或 opcode 为 47 且 funct5 为 2。后者不申请 STQ，所以现有 rv32im 限制仍容许这类编码。

`PipelineSyncWidth.exact` 证明了原 access 与缩减后条件等价，保留了非法位宽或 LR 类编码、对齐和翻译许可检查。仿真仅覆盖表中实例，未把全部 LR 类编码或全部非对齐访问断言为必然失配。
