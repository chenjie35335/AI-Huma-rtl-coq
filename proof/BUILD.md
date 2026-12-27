# Rocq 9.0.1 复检

从仓库根目录运行。已安装 Rocq 9.0.1 时可以激活该环境，跳过第一行。安装脚本把 OCaml 4.14.4 和 Rocq 9.0.1 放到本项目的 `build/rocq9/opam`，其他 opam switch 保持不变。

```sh
scripts/huma_install9.sh
JOBS=24 scripts/huma_prove.sh all
```

日常开发用上面的命令增量编译。主要断言链闭合、公共依赖重大调整或交付时，再运行 `JOBS=24 scripts/huma_prove.sh validate` 集中复核。省略目标仍会触发 validate。最近一次独立内核复核为第 111 批，包含 3943 个项目模块。之后合入的证明按增量编译结果记录。

在 Linux 上可选用 `HUMA_AUDIT_CPUS` 限制串行假设审计的 CPU 集合。本机使用 `HUMA_AUDIT_CPUS=2-36:2`，格式遵循 `taskset -c`。默认不绑核。该选项不限制编译和内核复核的并行度。

机械硬盘上可选用 `HUMA_STAGE=1 HUMA_INCREMENTAL=1 JOBS=84 scripts/huma_prove.sh validate`。仅在并行复核时生效。需要 Linux 的 renameat2 目录交换和硬链接，/tmp 的空闲空间应大于当前 validation 目录加新记录的大小（本次约 2.1 GiB）。[临时缓存](../scripts/huma_stage.py) 在独占锁内复制日志和校验记录，由原校验器在副本上完成内核复核及哈希检查。成功后对内容未变的文件建立硬链接，写入变化项并原子交换持久目录。原路径始终指向持久存储。未启用时继续使用原路径。激活 Rocq 9 后运行 `python3 scripts/huma_stage_test.py` 可验证锁、增量复用、校验失败、中断及文件改动。

完整命令使用 `rocq makefile` 增量编译，再由 `scripts/huma_validate.py` 并行调用 `rocqchk -o` 复检。默认每个编译任务显示用时和峰值内存。仅编译可用 `scripts/huma_prove.sh all`。修改 `JOBS` 可调并行度。构建目录 `build/rocq9/check/` 只接收源码，原工作区的 `.vo`、`.vos` 和临时文件不会带入。

| 命令 | 范围 |
| --- | --- |
| `scripts/huma_rocqlib.sh validate` | 固定版本 VerilRocq 及 coqutil 的 19 个模块 |
| `scripts/huma_ptw.sh --proof-only` | 上述库、Sv32 分类与权限电路及其局部证明 |
| `scripts/huma_prove.sh validate` | 上述库、`verification/` 下所有 Rocq 电路、`proof/` 下所有 Rocq 证明 |

检查器的两个 `*_Notation.v` 片段由相邻的 `*_Circuit.v` 和 `*_Verification.v` 通过 `Load` 加载，修改这些片段会触发依赖重编译。其余生成文件直接按模块编译。生成声明所依赖的实际 RTL 和补丁见 [DUT 说明](../verification/dut/README.md) 与 [参考模型说明](../verification/reference/README.md)。

Rocq 9.0.1 的 `rocqchk` 读取带有 `PrimString` 原语的字节码时会报错。脚本在 DUT 原生模块和分页解码证明上使用默认内核归约，在其余独立模块上通过 `-bytecode-compiler yes` 加速声明计算。`HumaDutAudit`、`HumaDutUnique`、`HumaDutDecl`、`HumaDutGuard`、`HumaDutInput*`、`HumaDutSlots*`、`HumaEmbed`、`HumaRef*` 与依赖这些模块的证明，分别以 `-norec` 检查本模块，避免重复计算。依赖关系由 `rocq makefile` 生成的 `.Makefile.full.d` 提供。脚本逐项核对所有分组实际加载的库是否在至少一组中经过检查，任何遗漏或内核拒绝都会导致失败。所有分组复用同一目录下的产物，并在检查前后核对本地模块和检查器二进制的 SHA-256。可在 `build/rocq9/check/validation/` 查看分组日志、各组依赖的公理以及 `artifacts.sha256`。也可用 `HUMA_SERIAL=1 scripts/huma_prove.sh validate` 运行 Makefile 的单次递归检查，该路径在 `HumaWires.keys_checked` 上耗时较长。

脚本用同一个文件锁串行化多次构建。构建时若源码有变化，本次检查会报告过期，重跑会使用最新版本。完整验证成功后，可在 `build/rocq9/check` 内使用 `sha256sum -c full.validate.sha256` 核对该次源码快照。此哈希只校验本次编译的 Rocq 源文件。整机正确性仍取决于定理前提、参考模型与实际接线，核验时应查看具体命题和 `Print Assumptions`。

内核检查默认每次全量执行。在本机可信构建目录中，后续可用 `HUMA_INCREMENTAL=1 scripts/huma_prove.sh validate`。脚本逐组解析成功日志，并对比 `validation/*.json` 中记录的命令、检查器、编译器、检查脚本、日志、实际加载的项目与外部库 `.vo`、项目源码和对应 `Load` 片段。任一项变化或证据缺失都会触发该组重检。所有分组仍需满足同一依赖覆盖检查。缓存本身没有数字签名，勿从不可信来源导入。

完整构建在编译后由 `scripts/huma_assumptions.py` 导入整机顶层并执行
`Print Assumptions HumaDutProofScope.ProofScope.execution`。报告位于
`build/rocq9/check/audit/prefix.log`。正常的 `validate` 并行运行假设审计与
内核复检，二者均须成功。直接编译单个证明文件不会触发该审计。增量模式下，
审计缓存核对顶层依赖闭包、工具、安装库和审计日志。内核复检在单次运行内
复用相同路径的解析结果，结束时重查路径和依赖摘要。

## 并行开发用的冻结快照

统一编译会逐个替换 `.vo`。在同一目录中混用前后两批依赖可能触发 `inconsistent assumptions`。一次完整验证通过后，可以在项目根目录运行以下命令。示例中的 `batch1` 是自选的新目录名。

```bash
source scripts/huma_rocq9.sh
python3 scripts/huma_freeze.py --wait batch1
source build/rocq9/snapshots/batch1/env.sh
(cd build/rocq9/snapshots/batch1 && sha256sum --quiet --check snapshot.sha256)
```

冻结脚本持共享锁，核对源码、项目文件、内核检查器与编译产物清单，生成只读目录。开发时在独立工作目录中使用 `rocq compile "${args[@]}" -Q . Huma HumaDutExample.v`，将示例文件名替换为本地证明文件。正式合并仍运行 `scripts/huma_prove.sh validate`。脚本的完整性测试可用 `python3 scripts/huma_freeze_test.py` 运行。

## 环境与审计范围

本机复检使用 Bash、Git、Python 3.10、GNU Make、GNU time、rsync、flock、opam 和 OCaml 编译环境。Rocq 9.0.1 安装需包含 `rocqchk`。只复检已生成的文件时，不需要两个外部的生成器工作区。

重生成时，`CHIRVFORMAL` 指向参考模型检出目录，默认是 `../nutshell-coq/riscv-spec-core`。`VERILROCQ_LAB` 指向 [verilrocq-lab](https://github.com/liuyic00/verilrocq-lab/tree/84f5579092126158ba4a487a614bc9008045dda5)，默认是 `../verilrocq-lab`，本次版本为 `84f5579092126158ba4a487a614bc9008045dda5`。先在生成器使用的 Python 3.11 中安装 pyslang 和 pyosys，再运行 checker 生成脚本。

`huma_assumptions.py` 对重新计算与缓存命中的报告执行相同检查。当前白名单精确列出十个 PrimInt63 和 PrimString 原语及类型。额外声明、条目缺失、重复项或非预期报告格式都会使构建失败。该审计针对顶层定理的依赖，不能排除命题本身含有未证明的前提。

### 复检流水级串联、跳转和整数写回示例

加载上述快照的 `env.sh` 后，在对应版本的仓库根目录执行。流水级串联示例只依赖时间关系库。JAL 示例使用已推导的 LDQ 隔离结论。整数写回示例包括 #69–70 和允许停顿的 #17–24、#62–70。`register_from_ports` 展开旁路仲裁条件，可用于检查接口是否重新引入操作数等式或写回标签前提。`register_all` 核对带 CSR 条件的全部 checker 入口，`zero_sources` 核对双零源时的优先断言。

```bash
example_dir=$(mktemp -d)
{
  echo 'From Stdlib Require Import Arith Lia.'
  echo 'From Huma Require Import HumaDutPipelineSlotTrace.'
  sed -n '/^Section ChainExample\.$/,/^End ChainExample\.$/p' proof/README.md
} >"$example_dir/ChainExample.v"
rocq compile -q "${args[@]}" "$example_dir/ChainExample.v"
{
  sed '/^Module PipelineFlow\./,$d' proof/HumaDutPipelineFlow.v
  echo 'From Huma Require Import HumaDutPipelineFlow HumaDutCheckerOnly.'
  echo 'From Huma Require Import HumaDutPipelineDirect HumaDutGprPositiveLookup.'
  echo 'From Huma Require Import HumaDutPipelineSv32Store HumaDutPipelineFetchReport HumaDutPipelineStoreMasks.'
  echo 'From Huma Require Import HumaDutPipelineLoadReport HumaDutPipelineLoadPayload HumaDutPipelineLoadWrite HumaDutPipelineLoadChecker.'
  echo 'From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStoreUnique HumaDutPipelineAddress HumaDutPipelineStorePending HumaDutPipelineStoreInterleave HumaDutPipelineStoreCancel HumaDutPipelineStoreResource.'
  echo 'From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelinePageReport HumaDutFaultData HumaDutFaultStore HumaDutPipelineStore HumaDutIrqWinner HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory HumaDutBus.'
  echo 'From Huma Require Import HumaDutPipelineNormal HumaDutGprOrigin HumaDutGprOriginMatch HumaDutRobDoneSpan HumaDutPipelineWalk HumaDutPipelineNormalWalk HumaDutKnownMismatch.'
  sed -n '/^Section LinkExample\.$/,/^End LinkExample\.$/p' proof/README.md
  sed -n '/^Section Example\.$/,/^End Example\.$/p' proof/README.md
  echo 'From Huma Require Import HumaDutPipelineBranchRoute HumaDutPipelineSourceValue HumaDutNpcDeepRecord HumaDutOrdinaryEntry HumaDutMatchReplay HumaDutPipelineBranch.'
  sed -n '/^Section BranchExample\.$/,/^End BranchExample\.$/p' proof/README.md
} >"$example_dir/JumpExample.v"
{
  sed '/^Module PipelineArithmetic\./,$d' proof/HumaDutPipelineArithmetic.v
  echo 'From Huma Require Import HumaDutCsrPathExact HumaDutChecker HumaDutPipelineArithmetic HumaDutWbRob HumaDutWbRobNonzero
    HumaDutWbRobTransition HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldRelay
    HumaDutNpcDeepLdIqFeed HumaDutGprIqGrant HumaDutGprIqLayout HumaDutPipelineRegisterReference
    HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldWideTime HumaDutStqFastTypeQBHeldSeedOnce
    HumaDutCheckerOnly HumaDutPipelineRegisterWindow HumaDutPipelineRegisterGrant HumaDutAddMove HumaDutStqDataVersion HumaDutNpcDeepLdIqWakeWindow HumaDutNpcDeepLdIqWakeAccount.'
  sed -n '/^Section RegisterExample\.$/,/^End RegisterExample\.$/p' proof/README.md
  echo 'From Huma Require Import HumaDutPipelineIntegerReport.'
  sed -n '/^Section IntegerExample\.$/,/^End IntegerExample\.$/p' proof/README.md
  echo 'From Huma Require Import HumaDutPipelineImmediateWake HumaDutOrdinaryEntry HumaDutMoveRoute.'
  sed -n '/^Section ClearExample\.$/,/^End ClearExample\.$/p' proof/README.md
} >"$example_dir/RegisterExample.v"
rocq compile -q "${args[@]}" "$example_dir/RegisterExample.v"
rocq compile -q "${args[@]}" "$example_dir/JumpExample.v"
```

### 流水线分项审计

顶层定理没有引用全部独立入口。可以在上文的冻结快照上合并检查 847 个定理，避免对共享依赖反复执行 `Print Assumptions`。这里的定理数不计入 checker 的断言数。先加载快照的 `env.sh`，在快照外生成临时文件。

```bash
audit_dir=$(mktemp -d)
cat >"$audit_dir/AuditPipeline.v" <<'EOF'
From Huma Require Import HumaDutPipelineWidth HumaDutPipelineOrderRob HumaDutCsrPathRefReach
 HumaDutStqFastTypeQBSingleChecker HumaDutCheckerOnly HumaDutCsrPathPendingHold HumaDutFrontRetired
 HumaDutCsrPathPendingControl HumaDutNpcDeepJalRecNext HumaDutStqFastTypeQBDChecker HumaDutPipelineStore HumaDutNpcDeepPartLoad.
From Huma Require Import HumaDutPipelineActive HumaDutPipelineValid HumaDutCsrPathIqZeroRetire
 HumaDutNpcDeepPartGeneration HumaDutStqFastTypeQBDControl.
From Huma Require Import HumaDutPipelineField HumaDutPipelineArithmetic HumaDutCsrPathIqByRetire
 HumaDutCsrPathIqByAccount HumaDutStqFastTypeQBFResponse HumaDutStqFastTypeQBFChecker.
From Huma Require Import HumaDutPipelineLoad HumaDutStqFastTypeQBFPacket HumaDutPipelineEnable.
From Huma Require Import HumaDutPipelineControl HumaDutPipelineBranch HumaDutPipelineClass HumaDutPipelineNoWrite HumaDutCsrPathIqVersion HumaDutStqFastTypeQBFwdTight HumaDutNpcDeepLdFlow HumaDutCsrPathIqReserved.
From Huma Require Import HumaDutPipelineJump HumaDutNpcDeepLdPolicy HumaDutPipelineTransport HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutPipelineKind HumaDutPipelineFault HumaDutStqFastTypeQBHeldChecker
 HumaDutStqFastTypeQBHeldPacket HumaDutStqFastTypeQBHeldRefine HumaDutStqFastTypeQBHeldWalk
 HumaDutCsrPathIqPoolCount HumaDutGprOpTrace HumaDutGprPositiveReplay HumaDutStqFastTypeQBWidthSent.
From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatExact HumaDutNpcDeepLdBrControl.
From Huma Require Import HumaDutPipelineFlow HumaDutPipelineLink HumaDutPipelineSource HumaDutCsrPathIqDependency
 HumaDutStqFastTypeQBHeldPressure HumaDutNpcDeepLdIssue HumaDutNpcDeepLdFinish HumaDutNpcDeepLdDefer.
From Huma Require Import HumaDutPipelineIssue HumaDutPipelineOccupancy HumaDutNpcDeepBackHistory HumaDutCsrPathRowHistory HumaDutGprIqHistory HumaDutNpcDeepIqHistory HumaDutCsrPathIqPrepaid HumaDutStqFastTypeQBHeldBound.
From Huma Require Import HumaDutPipelineDestination HumaDutPipelineDestination HumaDutPipelineDelivery HumaDutArithmeticRoute HumaDutStqFastTypeQBHeldWideTime HumaDutNpcDeepLdIntact HumaDutNpcDeepLdSample.
From Huma Require Import HumaDutPipelineVersion HumaDutCsrPathIqVersionCsr HumaDutStqFastTypeQBHeldOnceWindow
 HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqUnique.
From Huma Require Import HumaDutPipelineCell HumaDutCsrPathIqRatAlign HumaDutCsrPathIqAmoTrace.
From Huma Require Import HumaDutPipelineInteger HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldDest
 HumaDutStqFastTypeQBHeldRespond HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqCard.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutPipelineCompletion HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldGap HumaDutStqFastTypeQBHeldDelivery
 HumaDutNpcDeepLdIqFit HumaDutNpcDeepLdIqFree HumaDutCsrPathIqMoveOnly.
From Huma Require Import HumaDutPipelineWriteback HumaDutStqFastTypeQBHeldSlow HumaDutNpcDeepLdIqPicker.
From Huma Require Import HumaDutPipelineAge HumaDutStqFastTypeQBHeldAll HumaDutStqFastTypeQBHeldIssued
 HumaDutNpcDeepLdIqRelease HumaDutCsrPathIqOncePool HumaDutCsrPathIqOnceRank.
From Huma Require Import HumaDutPipelineJoint HumaDutNpcDeepLdIqReturn HumaDutNpcDeepLdIqBlock HumaDutStqFastTypeQBHeldIntSafe
 HumaDutCsrPathIqRingFinish HumaDutCsrPathIqFillDepth HumaDutCsrPathIqFillClosure.
From Huma Require Import HumaDutPipelineHold HumaDutPipelineDispatch HumaDutPipelinePending HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldWaiting HumaDutStqFastTypeQBHeldCover HumaDutPipelineSerial HumaDutPipelineRecovery HumaDutCsrPathIqPtrFinish HumaDutStqFastTypeQBHeldMaskMul HumaDutNpcDeepLdIqEarlier.
From Huma Require Import HumaDutPipelineSlotTrace HumaDutPipelineRecovery HumaDutPipelineFlow HumaDutNpcDeepLdIqDivGuard HumaDutCsrPathIqLiveFinish HumaDutCsrPathIqAfterDisjoint HumaDutPipelineArithmetic HumaDutPipelineLink.
From Huma Require Import HumaDutPipelineQuiet HumaDutStqFastTypeQBHeldQuiet HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairControl HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdIqSupplied HumaDutPipelineArithmetic.
From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineSeed HumaDutPipelineCoverage HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBHeldSeedExclusive HumaDutNpcDeepLdIqReplay HumaDutNpcDeepLdIqCarry HumaDutNpcDeepLdIqStall HumaDutNpcDeepLdIqMemory HumaDutCsrPathIqPairMemory.
From Huma Require Import HumaDutPipelineLsu HumaDutCsrPathIqIssuer HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqNoSc HumaDutStqFastTypeQBWakeHistory.
From Huma Require Import HumaDutCsrPathIqLoadMatch HumaDutCsrPathIqLoadRead HumaDutCsrPathIqLoadPropagate HumaDutCsrPathIqLoadSelect HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqAgDest HumaDutStqFastTypeQBWakeLaunch HumaDutStqFastTypeQBWakeCompact.
From Huma Require Import HumaDutPipelineArithmetic HumaDutPipelineRegisterWindow HumaDutPipelineRegisterGrant HumaDutPipelineRegisterReference HumaDutPipelineRegisterVersion HumaDutPipelineRegisterDecode HumaDutNpcDeepLdIqReplay HumaDutNpcDeepLdIqFetch HumaDutNpcDeepLdIqVersion HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqReads HumaDutNpcDeepLdIqPrf HumaDutCsrPathIqOperandAlu HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeName HumaDutStqFastTypeQBWakeWindow.
From Huma Require Import HumaDutPipelineArithmetic HumaDutPipelineSourceValue HumaDutPipelineBranchRoute HumaDutPipelineBranchOwner HumaDutPipelineBranchSample HumaDutPipelineBranchPorts HumaDutPipelineBranchRead HumaDutPipelineBranchFields HumaDutCsrPathIqOperandMap HumaDutCsrPathIqOperandBranch HumaDutPipelineOperandReference HumaDutPipelineOperandWindow HumaDutCsrPathIqOperandImmediate HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqOperands HumaDutNpcDeepLdIqWakeWindow HumaDutNpcDeepLdIqWakeRead HumaDutNpcDeepLdIqWakeAccount HumaDutNpcDeepLdIqWakeHistory HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeVector HumaDutStqFastTypeQBWakePulse1 HumaDutStqFastTypeQBWakePulse2.
From Huma Require Import HumaDutPipelineIntegerReport HumaDutPipelineImmediateUpper HumaDutPipelineImmediatePc HumaDutPipelineImmediateFinal HumaDutPipelineImmediateWindow HumaDutPipelineImmediateReplay HumaDutPipelineImmediateAlu HumaDutPipelineImmediateDrive HumaDutPipelineImmediateLatch HumaDutPipelineImmediateSource HumaDutPipelineBranchRoute HumaDutPipelineBranchSample HumaDutPipelineWakeSource HumaDutPipelineWake HumaDutNpcDeepLdIqBusyWindow HumaDutNpcDeepLdIqBusyAnswer HumaDutNpcDeepLdIqBusyHistory HumaDutNpcDeepLdIqBusyEdge HumaDutStqFastTypeQBWakeSeed HumaDutStqFastTypeQBWakeAnswer HumaDutStqFastTypeQBWakeAlu.
From Huma Require Import HumaDutPipelineIntegerReport HumaDutPipelineImmediateAdd HumaDutPipelineImmediateWake HumaDutPipelineImmediateMove HumaDutPipelineArithmetic HumaDutPipelineImmediateUpper HumaDutPipelineImmediateFinal HumaDutNpcDeepLdIqBruPressure HumaDutNpcDeepLdIqBruRelay HumaDutStqFastTypeQBWakeCsr.
From Huma Require Import HumaDutPipelineIntegerReport HumaDutPipelineRegisterExtra HumaDutPipelineRegisterWide HumaDutPipelineImmediateLogic HumaDutPipelineImmediateReplay HumaDutPipelineLinkInputs HumaDutPipelineLinkLiteral HumaDutPipelineLinkPacket HumaDutPipelineLinkRead HumaDutPipelineLinkHold HumaDutPipelineLinkWidth HumaDutPipelineLinkGrant HumaDutPipelineDestination HumaDutPipelineImmediatePcOrigin HumaDutNpcDeepLdIqStdPressure HumaDutNpcDeepLdIqStaPressure HumaDutStqFastTypeQBWakeMul.
From Huma Require Import HumaDutPipelineResult HumaDutPipelineImmediateStall HumaDutPipelineImmediateDrive HumaDutPipelineImmediateAlu HumaDutPipelineImmediatePacket HumaDutPipelineLinkTrace HumaDutPipelineLinkSource HumaDutPipelineLinkReturn HumaDutPipelineFlow HumaDutPipelineProductRead HumaDutPipelineProductReplay HumaDutPipelineProduct HumaDutPipelineDivideReplay HumaDutPipelineDivide HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastTypeQBWakeAnswer HumaDutStqFastTypeQBWakeCsrWindow HumaDutStqFastTypeQBWakeCsrLate.
From Huma Require Import HumaDutPipelineNormal HumaDutPipelineIqRead HumaDutNpcDeepLdIqBusyWindow HumaDutPipelineProductStall HumaDutStqFastTypeQBWakeCsrResident HumaDutStqFastTypeQBWakeCsrEmpty HumaDutStqFastTypeQBWakeCsrFirst.
From Huma Require Import HumaDutFifoContext HumaDutFrontCarry HumaDutFrontCarryValid HumaDutFrontCarryRetired HumaDutPipelineWalk HumaDutPipelineNormalWalk HumaDutPipelineSymmetry HumaDutPipelineIntegerReport HumaDutPipelineLsuRead HumaDutNpcDeepLdIqLsuStable HumaDutNpcDeepLdIqLsuOwner HumaDutNpcDeepLdIqLsuWake HumaDutStqFastTypeQBWakeCsrBinary HumaDutStqFastTypeQBWakeCsrFma HumaDutPipelineHeldSleep.
From Huma Require Import HumaDutPipelineBypass HumaDutPipelineBranchSample HumaDutPipelineBranchRoute HumaDutCsrPathIqDependency HumaDutStqFastTypeQBWakeCsrZero HumaDutStqFastTypeQBWakeCsrSource HumaDutNpcDeepLdIqLsuStable HumaDutNpcDeepLdIqAluPast HumaDutPipelineWakeDivAge HumaDutKnownMismatch.
From Huma Require Import HumaDutPipelineDirect HumaDutPipelineWakeActive HumaDutPipelineWakeRun HumaDutPipelineWakeDivDelay HumaDutPipelineWakeDivMask HumaDutPipelineWakeDivOwner HumaDutPipelineWakeDivResponse HumaDutStqFastTypeQBWakeCsrComplete HumaDutStqFastTypeQBWakeCsrHead HumaDutStqFastTypeQBWakeMux HumaDutNpcDeepLdIqLsuDefer HumaDutNpcDeepLdIqLsuSpan HumaDutNpcDeepLdIqLsuSecond HumaDutPipelineHeldSource.
From Huma Require Import HumaDutPipelineAlignment HumaDutPipelineCarryTracked HumaDutPipelineWakeBefore HumaDutPipelineWakeFinal HumaDutPipelineWakeReverse HumaDutPipelineWakeYoung HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuFaultBit HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuStableData HumaDutStqFastTypeQBHeldQuiet.
From Huma Require Import HumaDutPipelinePageReport HumaDutPipelineStoreFault HumaDutPipelineCarrySource HumaDutNpcDeepLdIqLsuCross HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineCarryHistory HumaDutPipelineWakeSurvive HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqBusyAnswer.
From Huma Require Import HumaDutPipelineStorePorts HumaDutPipelineStoreMasks HumaDutNpcDeepLdIqLsuCause HumaDutNpcDeepLdIqLsuConsistent HumaDutNpcDeepLdIqLsuRetire HumaDutPipelineCarryWake HumaDutPipelineWakeAluSafe.
From Huma Require Import HumaDutPipelineDataReport HumaDutPipelineSv32Store HumaDutPtwDataChild HumaDutPtwDataFlags HumaDutPtwDataPermit HumaDutPipelineWakeRecent HumaDutNpcDeepLdIqLsuAge HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuVersion.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuPairs HumaDutPipelineWakeEarly HumaDutPipelineWakeFind HumaDutPipelineWakeMulMask HumaDutPipelineWakeMulProtected HumaDutPipelineWakeStore HumaDutPipelineWriteConflict HumaDutPipelineWriteIndex HumaDutStqFastTypeQBHeldReplay HumaDutStqFastTypeQBWakeMul.
From Huma Require Import HumaDutPipelineOverlap HumaDutPipelineWriteMixed HumaDutPipelineWriteEvidence HumaDutPipelineWriteMux HumaDutPipelineWriteLaunch HumaDutPipelineWriteDcl HumaDutPipelineWriteDuplicate HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutPipelineWriteWinner HumaDutPipelineL1Unique HumaDutPipelineL1Rank HumaDutPipelineL1Bus HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuTlCheck.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStoreStrobe HumaDutPipelineStoreUnique HumaDutPipelineLoadUnique HumaDutPipelineLoadRetry HumaDutPipelineWriteCollision HumaDutPipelineWriteCause HumaDutPipelineWritePort HumaDutPipelineWriteCache HumaDutPipelineWriteOwn HumaDutPipelineRpUnique HumaDutPipelineRpNext HumaDutPipelineRpMux HumaDutNpcDeepLdIqRpSelect HumaDutNpcDeepLdIqRpLaunch.
From Huma Require Import HumaDutPipelineStorePending HumaDutPipelineLoadPending HumaDutPipelineRpCollision HumaDutPipelineAgUnique HumaDutPipelineAgState HumaDutPipelineWriteOverlap HumaDutPipelineWriteHistory HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpUnique.
From Huma Require Import HumaDutNpcDeepLdIqRpAg HumaDutNpcDeepLdIqRpIssued HumaDutNpcDeepLdIqRpTarget HumaDutPipelineDcw HumaDutPipelineDcwBridge HumaDutPipelineDcwLaunch HumaDutPipelineWriteCause HumaDutPipelineWriteState HumaDutPipelineWriteWindow.
From Huma Require Import HumaDutPipelineEpoch HumaDutPipelineStoreInterleave HumaDutPipelineWriteWindow HumaDutPipelineWriteKilled HumaDutPipelineWriteEvent HumaDutPipelineWriteCross HumaDutPipelineWriteRs HumaDutPipelineWriteSteady HumaDutPipelineWriteInterleave.
From Huma Require Import HumaDutNpcDeepLdIqS2Clean HumaDutNpcDeepLdIqS2Origin HumaDutNpcDeepLdIqS2Winner HumaDutNpcDeepLdIqS2Priority HumaDutPipelineRetry HumaDutPipelineRetryDescent HumaDutPipelineRetryGap HumaDutPipelineRetryGrant HumaDutPipelineRetryKept HumaDutPipelineRetryTrail HumaDutPipelineRetryWho HumaDutPipelineWriteDescent HumaDutPipelineWriteGap HumaDutPipelineWriteLoss HumaDutPipelineWritePressure HumaDutPipelineWritePause HumaDutPipelineWriteDuration HumaDutPipelineWriteMask HumaDutPipelineWriteCancel HumaDutPipelineStoreCancel.
From Huma Require Import HumaDutPipelineMshrAlloc HumaDutPipelineStorePhysical HumaDutPipelineStoreResource HumaDutPipelineWriteResource HumaDutPipelineWriteCount HumaDutPipelineWriteRank HumaDutPipelineWriteSix HumaDutPipelineWriteEight HumaDutPipelineFill HumaDutPipelineFillMux HumaDutNpcDeepLdIqS2Launch HumaDutNpcDeepStaTlbReply HumaDutNpcDeepStaTlbMode.
From Huma Require Import HumaDutPipelineWriteFault HumaDutPipelineWriteService HumaDutPipelineWriteBranch HumaDutPipelineFillRun HumaDutPipelineFillHistory HumaDutPipelineFillAxi HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbWalk HumaDutNpcDeepStaTlbHits.
From Huma Require Import HumaDutPipelineStoreMapped HumaDutPipelineWriteClass HumaDutPipelineWriteVolume HumaDutPipelineWriteBacklog HumaDutPipelineFillSend HumaDutPipelineFillDelay HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbWalkPort.
From Huma Require Import HumaDutPipelineSv32Load HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutPipelineLoadPayload HumaDutPipelineLoadAddress HumaDutPipelineLoadWrite HumaDutPipelineWriteStall HumaDutPipelineWriteEpisode HumaDutPipelineStoreStall HumaDutPipelineFillTransfer HumaDutPipelineFillWait HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPeek.
From Huma Require Import HumaDutPipelineLoadLane HumaDutPipelineLoadChecker HumaDutPipelineLoadCsr HumaDutPipelinePassive HumaDutPipelineFillTransit HumaDutPipelineFillStay HumaDutPipelineWriteReply HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbTag.
From Huma Require Import HumaDutPipelineLoadRaw HumaDutPipelineLoadExtract HumaDutPipelineEpochStep HumaDutPipelineWriteCurrent HumaDutPipelineLoadPhysical HumaDutPipelineLoadEffective HumaDutPipelineLoadVirtual HumaDutPipelineLoadImm HumaDutPipelineLoadOffset HumaDutPipelineWriteParkState HumaDutPipelineWriteParkHit HumaDutPipelineWriteParkData HumaDutPipelineWriteStamp HumaDutPipelineWriteStampPair HumaDutPipelineWriteStampSource HumaDutPipelineWriteStampTrail HumaDutNpcDeepStaTlbBitmap HumaDutNpcDeepStaTlbCache HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbHitWay HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbResident HumaDutNpcDeepStaTlbWrite.
From Huma Require Import HumaDutPipelineEpochLaunch HumaDutPipelineEpochCount HumaDutPipelineEpochGap HumaDutPipelineEpochInterval HumaDutPipelineEpochResident HumaDutPipelineEpochStage HumaDutPipelineEpochWrap HumaDutPipelineLoadPaBus HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaSelect HumaDutPipelineLoadPaStep HumaDutPipelineLoadValue HumaDutNpcDeepStaTlbPath.
From Huma Require Import HumaDutPipelineEpochFirst HumaDutPipelineEpochReply HumaDutPipelineEpochBefore HumaDutPipelineEpochCost HumaDutPipelineEpochTight HumaDutPipelineEpochRest HumaDutPipelineEpochDistinct HumaDutPipelineEpochPressure HumaDutPipelineEpochBank HumaDutPipelineEpochQueue HumaDutPipelineEpochAllow HumaDutPipelineLoadWordBank HumaDutPipelineLoadWordPort HumaDutPipelineLoadWordRoute HumaDutPipelineLoadPaAccept HumaDutPipelineLoadPaForward HumaDutPipelineLoadPaMatch HumaDutPipelineLoadPaMode HumaDutPipelineLoadPaRead HumaDutPipelineLoadPaRoute HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaWire HumaDutPipelineWriteStampSource HumaDutPipelineWriteStampPair HumaDutNpcDeepStaTlbFault HumaDutNpcDeepStaTlbFill HumaDutNpcDeepStaTlbForward HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbRefill HumaDutNpcDeepStaTlbSource.
From Huma Require Import HumaDutNpcDeepStaTlbDispatchVA HumaDutNpcDeepStaTlbOperand HumaDutNpcDeepStaTlbOrigin HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbRouteVA HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbVaddr HumaDutPipelineEpochDelay HumaDutPipelineEpochFive HumaDutPipelineEpochForty HumaDutPipelineEpochNonempty HumaDutPipelineEpochRate HumaDutPipelineEpochTransition HumaDutPipelineEpochWake HumaDutPipelineLoadAgDecode HumaDutPipelineLoadAgField HumaDutPipelineLoadAgHistory HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgSum HumaDutPipelineLoadWord HumaDutPipelineWriteStampSource.
From Huma Require Import HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbDispHistory HumaDutNpcDeepStaTlbDispOffset HumaDutNpcDeepStaTlbDispRef HumaDutNpcDeepStaTlbDispRow HumaDutNpcDeepStaTlbDispSent HumaDutNpcDeepStaTlbDispValue HumaDutPipelineEpochConcurrent HumaDutPipelineEpochExact HumaDutPipelineEpochLimit HumaDutPipelineEpochPrior HumaDutPipelineEpochThird HumaDutPipelineEpochTriple HumaDutPipelineLoadAgOwner HumaDutPipelineLoadAgRaw HumaDutPipelineLoadAgSent HumaDutPipelineStoreEpoch.
From Huma Require Import HumaDutNpcDeepStaTlbBase HumaDutNpcDeepStaTlbDispRetire HumaDutPipelineEpochBudget HumaDutPipelineEpochDebit HumaDutPipelineEpochStart HumaDutPipelineLoadAgRoute HumaDutPipelineLoadAgStay HumaDutPipelineLoadForward HumaDutPipelineLoadRealign HumaDutPipelineLoadWordMux HumaDutPipelineLoadWordPins HumaDutPipelineLoadAgReady HumaDutNpcDeepStaTlbRead HumaDutNpcDeepStaTlbPrfMux HumaDutNpcDeepStaTlbPrfPort.
Definition pipeline_checks :=
 conj NpcDeepStaTlbBase.reduce
 (conj NpcDeepStaTlbBase.passes
 (conj NpcDeepStaTlbBase.priority
 (conj NpcDeepStaTlbDispRetire.equal
 (conj PipelineEpochBudget.cost
 (conj PipelineEpochDebit.necessary
 (conj PipelineEpochStart.first
 (conj PipelineLoadAgRoute.route
 (conj PipelineLoadAgRoute.origin
 (conj PipelineLoadAgStay.kept
 (conj PipelineLoadForward.aligned
 (conj PipelineLoadForward.commit
 (conj PipelineLoadRealign.aligned
 (conj PipelineLoadWordMux.select
 (conj PipelineLoadWordPins.value
 (conj PipelineLoadAgReady.chooses
 (conj NpcDeepStaTlbRead.port
 (conj NpcDeepStaTlbPrfMux.source
 (conj NpcDeepStaTlbPrfPort.circuit
 (conj NpcDeepStaTlbDispDecode.decode
 (conj NpcDeepStaTlbDispHistory.field
 (conj NpcDeepStaTlbDispOffset.extracted
 (conj NpcDeepStaTlbDispRef.bus
 (conj NpcDeepStaTlbDispRow.edge
 (conj NpcDeepStaTlbDispSent.sent
 (conj NpcDeepStaTlbDispValue.value
 (conj PipelineEpochConcurrent.isolated
 (conj PipelineEpochExact.old_enough
 (conj PipelineEpochExact.compare
 (conj PipelineEpochLimit.start
 (conj PipelineEpochLimit.measured
 (conj PipelineEpochPrior.origin
 (conj PipelineEpochThird.earlier
 (conj PipelineEpochTriple.distinct
 (conj PipelineEpochTriple.exclude
 (conj PipelineLoadAgOwner.writer
 (conj PipelineLoadAgRaw.fields
 (conj PipelineLoadAgSent.value
 (conj PipelineLoadAgSent.f3
 (conj PipelineStoreEpoch.from_banks
 (conj PipelineStoreEpoch.refine_write
 (conj PipelineStoreEpoch.priority
 (conj NpcDeepStaTlbDispatchVA.dispatch
 (conj NpcDeepStaTlbOperand.origin
 (conj NpcDeepStaTlbOperand.passes
 (conj NpcDeepStaTlbOrigin.chosen
 (conj NpcDeepStaTlbRetire.priority
 (conj NpcDeepStaTlbRouteVA.route
 (conj NpcDeepStaTlbStable.stable
 (conj NpcDeepStaTlbVaddr.history
 (conj PipelineEpochDelay.quiet
 (conj PipelineEpochFive.window
 (conj PipelineEpochFive.alternative
 (conj PipelineEpochForty.interval
 (conj PipelineEpochForty.classify
 (conj PipelineEpochNonempty.safe
 (conj PipelineEpochRate.weight
 (conj PipelineEpochTransition.state_in
 (conj PipelineEpochWake.blocked
 (conj PipelineLoadAgDecode.find
 (conj PipelineLoadAgField.step
 (conj PipelineLoadAgHistory.source
 (conj PipelineLoadAgLatch.source
 (conj PipelineLoadAgSum.source
 (conj PipelineLoadWord.selected
 (conj PipelineLoadWord.commit
 (conj PipelineLoadWord.registers
 (conj PipelineWriteStampSource.absent
 (conj PipelineEpochFirst.after
 (conj PipelineEpochFirst.required
 (conj PipelineEpochReply.prior
 (conj PipelineEpochBefore.origin
 (conj PipelineEpochCost.classify
 (conj PipelineEpochTight.minimum
 (conj PipelineEpochRest.skip
 (conj PipelineEpochDistinct.allocated
 (conj PipelineEpochPressure.three
 (conj PipelineEpochBank.period
 (conj PipelineEpochQueue.collision
 (conj PipelineEpochAllow.free
 (conj PipelineLoadWordBank.access
 (conj PipelineLoadWordPort.access
 (conj PipelineLoadWordRoute.issued
 (conj PipelineLoadPaAccept.stage
 (conj PipelineLoadPaForward.source_of
 (conj PipelineLoadPaMatch.aligned
 (conj PipelineLoadPaMode.physical
 (conj PipelineLoadPaRead.address
 (conj PipelineLoadPaRoute.origin
 (conj PipelineLoadPaSource.source
 (conj PipelineLoadPaVa.retained
 (conj PipelineLoadPaWire.at_port
 (conj PipelineWriteStampSource.tracking
 (conj PipelineWriteStampPair.histories
 (conj NpcDeepStaTlbFault.good_write
 (conj NpcDeepStaTlbFill.written
 (conj NpcDeepStaTlbForward.forwarded
 (conj NpcDeepStaTlbLookup.reduce
 (conj NpcDeepStaTlbPropagate.paths
 (conj NpcDeepStaTlbRefill.from_table
 (conj NpcDeepStaTlbSource.source
 (conj PipelineEpochLaunch.evaluate
 (conj PipelineEpochLaunch.unflushed
 (conj PipelineEpochLaunch.source
 (conj PipelineEpochLaunch.fired
 (conj PipelineEpochCount.wrap
 (conj PipelineEpochGap.density
 (conj PipelineEpochInterval.idle
 (conj PipelineEpochResident.disjoint
 (conj PipelineEpochStage.target
 (conj PipelineEpochWrap.elapsed
 (conj PipelineEpochWrap.classify
 (conj PipelineLoadPaBus.captured
 (conj PipelineLoadPaHistory.history
 (conj PipelineLoadPaHistory.latest
 (conj PipelineLoadPaReport.origin
 (conj PipelineLoadPaReport.ports
 (conj PipelineLoadPaSelect.selected_wire
 (conj PipelineLoadPaStep.raw
 (conj PipelineLoadValue.payload
 (conj PipelineLoadValue.exact_report
 (conj NpcDeepStaTlbPath.sound
 (conj PipelineLoadRaw.source
 (conj PipelineLoadExtract.selection
 (conj PipelineEpochStep.step
 (conj PipelineWriteCurrent.classify
 (conj PipelineLoadPhysical.address
 (conj PipelineLoadEffective.effective
 (conj PipelineLoadVirtual.sum
 (conj PipelineLoadImm.bus
 (conj PipelineLoadOffset.extracted
 (conj PipelineWriteParkState.blocked
 (conj PipelineWriteParkHit.current
 (conj PipelineWriteParkData.blocked
 (conj PipelineWriteStamp.feedback
 (conj PipelineWriteStampPair.classify
 (conj PipelineWriteStampSource.origin
 (conj PipelineWriteStampTrail.saved_prior
 (conj NpcDeepStaTlbBitmap.changed
 (conj NpcDeepStaTlbCache.table_hit
 (conj NpcDeepStaTlbHistory.synchronized
 (conj NpcDeepStaTlbHitWay.exists_way
 (conj NpcDeepStaTlbMemory.bus_value
 (conj NpcDeepStaTlbResident.snapshot
 (conj NpcDeepStaTlbWrite.step
 (conj PipelineLoadLane.selected
 (conj PipelineLoadLane.shift
 (conj PipelineLoadChecker.port
 (conj PipelineLoadChecker.checker
 (conj PipelineLoadChecker.necessary
 (conj PipelineLoadCsr.bank
 (conj PipelineLoadCsr.priority
 (conj PipelinePassive.exact_bank
 (conj PipelineFillTransit.progress
 (conj PipelineFillStay.persist
 (conj PipelineWriteReply.match_slot
 (conj NpcDeepStaTlbWitness.reduce
 (conj NpcDeepStaTlbTag.index
 (conj PipelineSv32Load.translated
 (conj PipelineSv32Load.load25
 (conj PipelineLoadPorts.checker17
 (conj PipelineLoadPorts.disabled
 (conj PipelineLoadPorts.next
 (conj PipelineLoadReport.priority
 (conj PipelineLoadPayload.issued
 (conj PipelineLoadPayload.priority
 (conj PipelineLoadAddress.registers
 (conj PipelineLoadWrite.result
 (conj PipelineLoadWrite.commit
 (conj PipelineLoadWrite.zero
 (conj PipelineLoadWrite.priority
 (conj PipelineWriteStall.classify
 (conj PipelineWriteEpisode.classify
 (conj PipelineStoreStall.priority
 (conj PipelineFillTransfer.progress
 (conj PipelineFillWait.waiting
 (conj NpcDeepStaTlbRecord.reduce
 (conj NpcDeepStaTlbLast.latest
 (conj NpcDeepStaTlbOwner.assigned
 (conj NpcDeepStaTlbPeek.tag
 (conj PipelineStoreMapped.priority
 (conj PipelineWriteClass.classify
 (conj PipelineWriteClass.choose
 (conj PipelineWriteVolume.required
 (conj PipelineWriteBacklog.pressure
 (conj PipelineWriteBacklog.six
 (conj PipelineFillSend.accepted_wait
 (conj PipelineFillDelay.silent
 (conj NpcDeepStaTlbSv32.returned
 (conj NpcDeepStaTlbStore.response
 (conj NpcDeepStaTlbWalkPort.computed
 (conj PipelineWriteFault.compare
 (conj PipelineWriteFault.trace
 (conj PipelineWriteService.limit
 (conj PipelineWriteBranch.budget
 (conj PipelineFillRun.continuous
 (conj PipelineFillRun.unblocked
 (conj PipelineFillHistory.aligned
 (conj PipelineFillAxi.quiet
 (conj NpcDeepStaTlbPort.chosen
 (conj NpcDeepStaTlbWalk.exact_pa
 (conj NpcDeepStaTlbHits.exact_pa
 (conj PipelineMshrAlloc.exclusive
 (conj PipelineStorePhysical.address
 (conj PipelineStoreResource.address
 (conj PipelineStoreResource.priority
 (conj PipelineWriteResource.compare
 (conj PipelineWriteResource.sufficient
 (conj PipelineWriteCount.limit
 (conj PipelineWriteRank.full
 (conj PipelineWriteSix.assigned
 (conj PipelineWriteEight.duration
 (conj PipelineFill.bounded
 (conj PipelineFill.capacity
 (conj PipelineFill.holds
 (conj PipelineFill.released
 (conj PipelineFillMux.read
 (conj NpcDeepLdIqS2Launch.separate
 (conj NpcDeepStaTlbReply.returned
 (conj NpcDeepStaTlbMode.issued
 (conj NpcDeepLdIqS2Clean.clean
 (conj NpcDeepLdIqS2Origin.origin
 (conj NpcDeepLdIqS2Winner.source
 (conj NpcDeepLdIqS2Priority.separate
 (conj PipelineRetry.first_clears
 (conj PipelineRetry.absent
 (conj PipelineRetry.drains
 (conj PipelineRetry.cleared
 (conj PipelineRetryDescent.trail_loss
 (conj PipelineRetryGap.precise
 (conj PipelineRetryGrant.returned
 (conj PipelineRetryKept.trail_at
 (conj PipelineRetryTrail.required
 (conj PipelineRetryTrail.collision
 (conj PipelineRetryWho.pressure
 (conj PipelineWriteDescent.earliest
 (conj PipelineWriteGap.delay
 (conj PipelineWriteLoss.connect
 (conj PipelineWriteLoss.compare
 (conj PipelineWritePressure.compare
 (conj PipelineWritePause.duration
 (conj PipelineWriteDuration.compare
 (conj PipelineWriteMask.forced
 (conj PipelineWriteCancel.sufficient
 (conj PipelineWriteCancel.compare
 (conj PipelineStoreCancel.priority
 (conj PipelineEpoch.fired
 (conj PipelineStoreInterleave.weaken
 (conj PipelineStoreInterleave.priority
 (conj PipelineWriteWindow.waiting
 (conj PipelineWriteKilled.forced
 (conj PipelineWriteEvent.live
 (conj PipelineWriteCross.compare
 (conj PipelineWriteRs.match_slot
 (conj PipelineWriteSteady.supply
 (conj PipelineWriteInterleave.sufficient
 (conj PipelineWriteInterleave.compare
 (conj NpcDeepLdIqRpAg.accepted
 (conj NpcDeepLdIqRpIssued.protected_row
 (conj NpcDeepLdIqRpTarget.held
 (conj NpcDeepLdIqRpTarget.pipe
 (conj PipelineDcw.fired
 (conj PipelineDcwBridge.transition
 (conj PipelineDcwLaunch.sent
 (conj PipelineWriteCause.accepted
 (conj PipelineWriteState.early
 (conj PipelineWriteWindow.crossing
 (conj PipelineStorePending.priority
 (conj PipelineStorePending.resolved
 (conj PipelineLoadPending.compare
 (conj PipelineLoadPending.reduce
 (conj PipelineLoadPending.history
 (conj PipelineLoadPending.exclusive
 (conj PipelineRpCollision.step
 (conj PipelineAgUnique.separated
 (conj PipelineAgUnique.track
 (conj PipelineAgState.fresh
 (conj PipelineWriteOverlap.compare
 (conj PipelineWriteHistory.origin
 (conj PipelineWriteHistory.back
 (conj NpcDeepLdIqRpResident.maintained
 (conj NpcDeepLdIqRpResident.position
 (conj NpcDeepLdIqRpUnique.direct
 (conj NpcDeepLdIqRpUnique.cross
 (conj NpcDeepLdIqRpUnique.excludes
 (conj PipelineStoreReport.priority
 (conj PipelineStoreReport.wake
 (conj PipelineStoreStrobe.address
 (conj PipelineStoreStrobe.alignment
 (conj PipelineStoreStrobe.strb
 (conj PipelineStoreStrobe.payload
 (conj PipelineStoreUnique.supported
 (conj PipelineStoreUnique.data
 (conj PipelineLoadUnique.separated
 (conj PipelineLoadUnique.unique
 (conj PipelineLoadUnique.resolve
 (conj PipelineLoadUnique.permitted
 (conj PipelineLoadRetry.reduce
 (conj PipelineWriteCollision.compare
 (conj PipelineWriteCollision.both
 (conj PipelineWriteCause.origin
 (conj PipelineWritePort.previous
 (conj PipelineWriteCache.selected
 (conj PipelineWriteOwn.supply
 (conj PipelineRpUnique.distinct
 (conj PipelineRpNext.source
 (conj PipelineRpMux.decision
 (conj NpcDeepLdIqRpSelect.distinct
 (conj NpcDeepLdIqRpSelect.ready
 (conj NpcDeepLdIqRpLaunch.start
 (conj PipelineWriteWinner.higher
 (conj PipelineWriteWinner.repeat_mixed
 (conj PipelineL1Unique.source
 (conj PipelineL1Unique.unique
 (conj PipelineL1Rank.slot
 (conj PipelineL1Bus.value_at
 (conj NpcDeepLdKeep.early
 (conj NpcDeepLdIqLsuBack.prior
 (conj NpcDeepLdIqLsuBack.before
 (conj NpcDeepLdIqLsuTlCheck.clean
 (conj NpcDeepLdIqLsuTlCheck.permitted
 (conj PipelineOverlap.overlap
 (conj PipelineWriteMixed.decision
 (conj PipelineWriteEvidence.compare
 (conj PipelineWriteEvidence.classify
 (conj PipelineWriteMux.selected
 (conj PipelineWriteMux.response
 (conj PipelineWriteLaunch.launch
 (conj PipelineWriteDcl.decoded
 (conj PipelineWriteDuplicate.sources
 (conj NpcDeepLdIqLsuTlMux.last
 (conj NpcDeepLdIqLsuHasData.sampled
 (conj NpcDeepLdIqLsuLaunch.pf
 (conj NpcDeepLdIqLsuPairs.active
 (conj PipelineWakeEarly.read
 (conj PipelineWakeFind.selected
 (conj PipelineWakeMulMask.valid
 (conj PipelineWakeMulProtected.sound
 (conj PipelineWakeStore.issued
 (conj PipelineWriteConflict.compare
 (conj PipelineWriteIndex.sampled
 (conj StqFastTypeQBHeldReplay.replay
 (conj StqFastTypeQBWakeMul.hit_port
 (conj StqFastTypeQBWakeMul.fast_port
 (conj PipelineDataReport.permission
 (conj PipelineDataReport.store25
 (conj PipelineDataReport.outputs
 (conj PipelineDataReport.priority
 (conj PipelineSv32Store.translated
 (conj PipelineSv32Store.store25
 (conj PipelineSv32Store.priority
 (conj PtwDataChild.selected
 (conj PtwDataFlags.level_true
 (conj PtwDataFlags.level_false
 (conj PtwDataPermit.classified
 (conj PtwDataPermit.circuit
 (conj PipelineWakeRecent.source
 (conj NpcDeepLdIqLsuAge.prior_retirement
 (conj NpcDeepLdIqLsuPort.wake
 (conj NpcDeepLdIqLsuVersion.stable
 (conj PipelineStorePorts.next
 (conj PipelineStorePorts.no_load
 (conj PipelineStorePorts.data
 (conj PipelineStorePorts.priority
 (conj PipelineStoreMasks.accepted
 (conj PipelineStoreMasks.masks
 (conj PipelineStoreMasks.enable
 (conj NpcDeepLdIqLsuCause.recover
 (conj NpcDeepLdIqLsuConsistent.stable
 (conj NpcDeepLdIqLsuRetire.replay
 (conj PipelineCarryWake.event
 (conj PipelineWakeAluSafe.permitted
 (conj PipelineFetchReport.selected
 (conj PipelineFetchReport.translated
 (conj PipelineFetchReport.integer25
 (conj PipelineFetchReport.store25
 (conj PipelineFetchReport.normal
 (conj PipelineFetchReport.arithmetic
 (conj PipelineFetchReport.store
 (conj PipelineCarryHistory.held
 (conj PipelineWakeSurvive.after
 (conj NpcDeepLdIqLsuPick.chooses
 (conj NpcDeepLdIqLsuPriority.exact_data
 (conj NpcDeepLdIqBusyAnswer.asleep_linked
 (conj PipelinePageReport.normal
 (conj PipelinePageReport.store25
 (conj PipelinePageReport.store
 (conj PipelinePageReport.integer25
 (conj PipelinePageReport.arithmetic
 (conj PipelineStoreFault.ordinary
 (conj PipelineStoreFault.port
 (conj PipelineStoreFault.checker
 (conj PipelineCarrySource.hold
 (conj NpcDeepLdIqLsuCross.prior
 (conj NpcDeepLdIqLsuDirect.actual
 (conj NpcDeepLdIqLsuStable.replayed
 (conj PipelineAlignment.quiet
 (conj PipelineAlignment.gap
 (conj PipelineAlignment.incompatible
 (conj PipelineAlignment.fails25
 (conj PipelineCarryTracked.hold
 (conj PipelineWakeBefore.prior
 (conj PipelineWakeFinal.hit_port
 (conj PipelineWakeReverse.absent
 (conj PipelineWakeYoung.excluded
 (conj NpcDeepLdIqLsuClean.recover
 (conj NpcDeepLdIqLsuFaultBit.on_trace
 (conj NpcDeepLdIqLsuResult.on_trace
 (conj NpcDeepLdIqLsuStableData.repeated
 (conj StqFastTypeQBHeldQuiet.reserved_lane
 (conj PipelineDirect.arithmetic
 (conj PipelineDirect.priority
 (conj PipelineDirect.store_fault
 (conj PipelineDirect.store
 (conj PipelineDirect.store_bare
 (conj PipelineWakeActive.available
 (conj PipelineWakeRun.fast
 (conj PipelineWakeDivDelay.delayed
 (conj PipelineWakeDivMask.survives
 (conj PipelineWakeDivOwner.owner
 (conj PipelineWakeDivResponse.hit_port
 (conj StqFastTypeQBWakeCsrComplete.priority
 (conj StqFastTypeQBWakeCsrHead.priority
 (conj StqFastTypeQBWakeMux.written
 (conj NpcDeepLdIqLsuDefer.repeated
 (conj NpcDeepLdIqLsuSpan.repeated
 (conj NpcDeepLdIqLsuSecond.unique
 (conj PipelineHeldSource.pressure
 (conj PipelineBypass.physical
 (conj PipelineBranchSample.physical
 (conj PipelineBranchRoute.alias
 (conj PipelineBranchRoute.same_priority
 (conj CsrPathIqDependency.automatic_front
 (conj StqFastTypeQBWakeCsrZero.clear
 (conj StqFastTypeQBWakeCsrSource.priority
 (conj NpcDeepLdIqLsuStable.wake
 (conj NpcDeepLdIqLsuStable.immediate
 (conj NpcDeepLdIqLsuStable.bypass
 (conj NpcDeepLdIqAluPast.locked
 (conj PipelineWakeDivAge.issued
 (conj KnownMismatch.diagnostic
 (conj KnownMismatch.machine_iff
 (conj KnownMismatch.fence
 (conj KnownMismatch.irq_presence
 (conj KnownMismatch.irq_code
 (conj KnownMismatch.ordinary
 (conj KnownMismatch.bare
 (conj FifoContext.maintained
 (conj FrontCarry.queue
 (conj FrontCarryValid.sent
 (conj FrontCarryRetired.issued
 (conj PipelineWalk.context
 (conj PipelineWalk.data_request
 (conj PipelineWalk.memory
 (conj PipelineNormalWalk.bare
 (conj PipelineNormalWalk.machine
 (conj PipelineNormalWalk.port
 (conj PipelineNormalWalk.checker
 (conj PipelineSymmetry.same
 (conj PipelineSymmetry.expand
 (conj PipelineSymmetry.issued
 (conj PipelineIntegerReport.share
 (conj PipelineLsuRead.wake
 (conj NpcDeepLdIqLsuStable.read
 (conj NpcDeepLdIqLsuOwner.deferred
 (conj NpcDeepLdIqLsuWake.hit
 (conj StqFastTypeQBWakeCsrBinary.remaining
 (conj StqFastTypeQBWakeCsrFma.zero
 (conj PipelineHeldSleep.busy
 (conj PipelineNormal.registers
 (conj PipelineNormal.facts
 (conj PipelineNormal.passes_iff
 (conj PipelineNormal.port
 (conj PipelineNormal.checker
 (conj PipelineIqRead.issued
 (conj PipelineIqRead.reduce
 (conj NpcDeepLdIqBusyWindow.dispatched
 (conj NpcDeepLdIqBusyWindow.wake
 (conj PipelineProductStall.route
 (conj StqFastTypeQBWakeCsrResident.origin
 (conj StqFastTypeQBWakeCsrEmpty.pending
 (conj StqFastTypeQBWakeCsrEmpty.vacant
 (conj StqFastTypeQBWakeCsrFirst.first
 (conj StqFastTypeQBWakeCsrFirst.priority
 (conj PipelineResult.run
 (conj PipelineImmediateStall.forward
 (conj PipelineImmediateDrive.drive_with
 (conj PipelineImmediateAlu.fired_flags
 (conj PipelineImmediatePacket.transfer_flags
 (conj PipelineLinkTrace.sent
 (conj PipelineLinkSource.allocated
 (conj PipelineLinkReturn.producer
 (conj PipelineFlow.jal_priority
 (conj PipelineProductRead.issued
 (conj PipelineProductReplay.run
 (conj PipelineProduct.readback_clear
 (conj PipelineDivideReplay.run
 (conj PipelineDivide.readback_clear
 (conj NpcDeepLdIqAgAnswer.reduce
 (conj StqFastTypeQBWakeAnswer.hit_port
 (conj StqFastTypeQBWakeCsrWindow.priority
 (conj StqFastTypeQBWakeCsrLate.priority
 (conj PipelineIntegerReport.base
 (conj PipelineIntegerReport.immediate
 (conj PipelineIntegerReport.registers
 (conj PipelineIntegerReport.zero_input
 (conj PipelineRegisterExtra.readback_clear
 (conj PipelineRegisterExtra.readback
 (conj PipelineRegisterWide.issued
 (conj PipelineRegisterWide.reduce
 (conj PipelineImmediateLogic.readback_clear
 (conj PipelineImmediateLogic.readback
 (conj PipelineImmediateLogic.shift
 (conj PipelineImmediateReplay.run
 (conj PipelineImmediateReplay.execute
 (conj PipelineLinkInputs.issued
 (conj PipelineLinkLiteral.select
 (conj PipelineLinkPacket.literal
 (conj PipelineLinkRead.read
 (conj PipelineLinkHold.hold
 (conj PipelineLinkHold.sampled
 (conj PipelineLinkWidth.fixed
 (conj PipelineLinkGrant.issued
 (conj PipelineDestination.jump_kind
 (conj PipelineImmediatePcOrigin.origin
 (conj NpcDeepLdIqStdPressure.excluded
 (conj NpcDeepLdIqStaPressure.excluded
 (conj StqFastTypeQBWakeMul.fast
 (conj PipelineIntegerReport.priority_clear
 (conj PipelineIntegerReport.value_clear
 (conj PipelineIntegerReport.controls
 (conj PipelineImmediateAdd.readback
 (conj PipelineImmediateAdd.result
 (conj PipelineImmediateAdd.move_clear
 (conj PipelineImmediateAdd.readback_clear
 (conj PipelineImmediateWake.read
 (conj PipelineImmediateMove.alias
 (conj PipelineArithmetic.decode
 (conj PipelineArithmetic.normal_clear
 (conj PipelineArithmetic.allocated_clear
 (conj PipelineArithmetic.readback_clear
 (conj PipelineImmediateUpper.upper_clear
 (conj PipelineImmediateUpper.add_zero_clear
 (conj PipelineImmediateFinal.readback_clear
 (conj NpcDeepLdIqBruPressure.pressure
 (conj NpcDeepLdIqBruPressure.retained
 (conj NpcDeepLdIqBruRelay.excluded
 (conj StqFastTypeQBWakeCsr.fast
 (conj PipelineIntegerReport.encoding
 (conj PipelineIntegerReport.value
 (conj PipelineIntegerReport.priority
 (conj PipelineIntegerReport.checker
 (conj PipelineImmediateUpper.upper
 (conj PipelineImmediateUpper.add_zero
 (conj PipelineImmediateUpper.result
 (conj PipelineImmediatePc.same
 (conj PipelineImmediateFinal.readback
 (conj PipelineImmediateFinal.result
 (conj PipelineImmediateFinal.lui
 (conj PipelineImmediateWindow.replay
 (conj PipelineImmediateReplay.from_issue
 (conj PipelineImmediateAlu.fired
 (conj PipelineImmediateDrive.drive
 (conj PipelineImmediateLatch.latched
 (conj PipelineImmediateSource.allocated
 (conj PipelineBranchRoute.broadcast
 (conj PipelineBranchRoute.history
 (conj PipelineBranchSample.sampled
 (conj PipelineWakeSource.direct
 (conj PipelineWakeSource.read
 (conj PipelineWakeSource.physical
 (conj PipelineWake.trace
 (conj PipelineWake.once_at
 (conj NpcDeepLdIqBusyWindow.reduce
 (conj NpcDeepLdIqBusyAnswer.reduce
 (conj NpcDeepLdIqBusyAnswer.asleep
 (conj NpcDeepLdIqBusyHistory.source
 (conj NpcDeepLdIqBusyEdge.step
 (conj StqFastTypeQBWakeSeed.source
 (conj StqFastTypeQBWakeAnswer.reduce
 (conj StqFastTypeQBWakeAlu.fast
 (conj PipelineArithmetic.broadcast
 (conj PipelineSourceValue.read
 (conj PipelineBranchRoute.zero_next
 (conj PipelineBranchRoute.reference
 (conj PipelineBranchRoute.route
 (conj PipelineBranchRoute.next
 (conj PipelineBranchRoute.priority
 (conj PipelineBranchRoute.checker
 (conj PipelineBranchOwner.origin
 (conj PipelineBranchSample.operand
 (conj PipelineBranchPorts.read
 (conj PipelineBranchRead.arrived
 (conj PipelineBranchRead.wires
 (conj PipelineBranchFields.sampled
 (conj CsrPathIqOperandMap.tags
 (conj CsrPathIqOperandBranch.sent
 (conj PipelineOperandReference.branch
 (conj PipelineOperandReference.jump
 (conj PipelineOperandReference.regpair
 (conj PipelineOperandReference.immediate
 (conj PipelineOperandWindow.issued
 (conj CsrPathIqOperandImmediate.issued
 (conj NpcDeepLdIqNetworks.port_data
 (conj NpcDeepLdIqOperands.port
 (conj NpcDeepLdIqWakeWindow.reduce
 (conj NpcDeepLdIqWakeRead.read
 (conj NpcDeepLdIqWakeAccount.reduce
 (conj NpcDeepLdIqWakeHistory.issued
 (conj StqFastTypeQBWakeStart.recover
 (conj StqFastTypeQBWakeVector.source
 (conj StqFastTypeQBWakePulse1.source
 (conj StqFastTypeQBWakePulse2.source
 (conj PipelineArithmetic.window
 (conj PipelineRegisterWindow.reduce
 (conj PipelineRegisterGrant.issued
 (conj PipelineRegisterReference.operands
 (conj PipelineRegisterVersion.named
 (conj PipelineRegisterDecode.both
 (conj NpcDeepLdIqReplay.from_issue
 (conj NpcDeepLdIqFetch.read
 (conj NpcDeepLdIqVersion.quiet
 (conj NpcDeepLdIqVersion.once_at
 (conj NpcDeepLdIqNetworks.data
 (conj NpcDeepLdIqReads.pair
 (conj NpcDeepLdIqPrf.circuit
 (conj CsrPathIqOperandAlu.issued
 (conj CsrPathIqOperandSent.both
 (conj CsrPathIqOperandMap.issued
 (conj StqFastTypeQBWakeCover.reduce
 (conj StqFastTypeQBWakeCover.event
 (conj StqFastTypeQBWakeName.name
 (conj StqFastTypeQBWakeWindow.prior
 (conj CsrPathIqLoadMatch.tag
 (conj CsrPathIqLoadMatch.issue
 (conj CsrPathIqLoadMatch.memory
 (conj CsrPathIqLoadRead.trace
 (conj CsrPathIqLoadPropagate.propagated
 (conj CsrPathIqLoadSelect.on_trace
 (conj NpcDeepLdIqAgAge.origin
 (conj NpcDeepLdIqAgDest.same
 (conj StqFastTypeQBWakeLaunch.dispatched
 (conj StqFastTypeQBWakeCompact.gate
 (conj PipelineLsu.exclude
 (conj PipelineLsu.resolve
 (conj CsrPathIqIssuer.memory_at
 (conj CsrPathIqIssuer.issue
 (conj CsrPathIqLoadResult.active
 (conj NpcDeepLdIqNoSc.excluded
 (conj StqFastTypeQBWakeHistory.reason
 (conj PipelineLastHit.same
 (conj PipelineSeed.powered
 (conj PipelineSeed.reduce
 (conj PipelineCoverage.combined
 (conj StqFastTypeQBHeldSeedOnce.reduce
 (conj StqFastTypeQBHeldSeedExclusive.unique
 (conj NpcDeepLdIqReplay.reduce
 (conj NpcDeepLdIqCarry.unchanged
 (conj NpcDeepLdIqStall.produced
 (conj NpcDeepLdIqMemory.kind
 (conj CsrPathIqPairMemory.integer_only
 (conj PipelineQuiet.reduce
 (conj StqFastTypeQBHeldQuiet.quiet
 (conj CsrPathIqPairUnique.unique
 (conj CsrPathIqPairUnique.next
 (conj CsrPathIqPairControl.exclusive
 (conj NpcDeepLdIqMemory.excluded
 (conj NpcDeepLdIqSupplied.reduce
 (conj PipelineArithmetic.readback
 (conj PipelineArithmetic.ordinary
 (conj PipelineArithmetic.replay
 (conj PipelineSlotTrace.trace
 (conj PipelineRecovery.ticket
 (conj PipelineFlow.automatic
 (conj PipelineFlow.jal
 (conj NpcDeepLdIqDivGuard.safe
 (conj CsrPathIqLiveFinish.live
 (conj CsrPathIqAfterDisjoint.distinct
 (conj PipelineLsu.origin
 (conj CsrPathIqIssuer.reduce
 (conj PipelineHold.interval
 (conj PipelineDispatch.reduce
 (conj PipelinePending.combined
 (conj PipelinePending.store
 (conj PipelinePending.reduce
 (conj StqFastTypeQBHeldSpan.span
 (conj StqFastTypeQBHeldWaiting.result
 (conj StqFastTypeQBHeldCover.combined
 (conj PipelineSerial.guard
 (conj PipelineRecovery.path
 (conj CsrPathIqPtrFinish.once
 (conj CsrPathIqPtrFinish.aligned_writer
 (conj StqFastTypeQBHeldMaskMul.guard
 (conj NpcDeepLdIqEarlier.origin
 (conj PipelineJoint.sufficient
 (conj PipelineJoint.fresh
 (conj PipelineJoint.delivery
 (conj PipelineJoint.recent
 (conj PipelineJoint.reduce
 (conj PipelineFlow.joint
 (conj NpcDeepLdIqReturn.maintained
 (conj NpcDeepLdIqReturn.at_port
 (conj NpcDeepLdIqBlock.excluded
 (conj StqFastTypeQBHeldIntSafe.safe
 (conj CsrPathIqRingFinish.recycle
 (conj CsrPathIqFillDepth.exact_step
 (conj CsrPathIqFillClosure.once
 (conj PipelineAge.fresh
 (conj PipelineAge.start_of
 (conj PipelineAge.long
 (conj PipelineAge.recent_of
 (conj PipelineFlow.isolated
 (conj StqFastTypeQBHeldAll.origin
 (conj StqFastTypeQBHeldAll.issued
 (conj StqFastTypeQBHeldIssued.reduce
 (conj NpcDeepLdIqRelease.fresh
 (conj CsrPathIqOncePool.reserved
 (conj CsrPathIqOnceRank.retired_once
 (conj PipelineCompletion.cleared
 (conj PipelineCompletion.distinct
 (conj PipelineWriteback.owner
 (conj PipelineWriteback.reduce
 (conj StqFastTypeQBHeldSlow.reduce
 (conj NpcDeepLdIqPicker.picker
 (conj NpcDeepLdIqPicker.fresh
 (conj PipelineCompletion.returned
 (conj PipelineCompletion.launched
 (conj PipelineCompletion.reduce
 (conj StqFastTypeQBHeldRelay.issued
 (conj StqFastTypeQBHeldGap.blocked
 (conj StqFastTypeQBHeldDelivery.reduce
 (conj NpcDeepLdIqFit.counted
 (conj NpcDeepLdIqFree.fresh
 (conj CsrPathIqMoveOnly.separated
 (conj CsrPathIqMoveOnly.reserved
 (conj CsrPathIqReserved.sufficient
 (conj CsrPathIqLimitReach.guards
 (conj CsrPathIqLimitReach.history
 (conj PipelineInteger.selected
 (conj PipelineInteger.reduce
 (conj StqFastTypeQBHeldOneIssue.unique
 (conj StqFastTypeQBHeldDest.owner
 (conj StqFastTypeQBHeldRespond.reduce
 (conj NpcDeepLdIqLifetime.untouched
 (conj NpcDeepLdIqGuard.issued_once
 (conj NpcDeepLdIqCard.fresh
 (conj PipelineCell.step
 (conj PipelineCell.retained
 (conj CsrPathIqRatAlign.automatic
 (conj CsrPathIqRatAlign.counted
 (conj CsrPathIqAmoTrace.ordinary
 (conj PipelineVersion.read
 (conj PipelineArithmetic.allocated
 (conj CsrPathIqVersionCsr.account
 (conj StqFastTypeQBHeldOnceWindow.resolve
 (conj NpcDeepLdIqHistory.source
 (conj NpcDeepLdIqHistory.once
 (conj NpcDeepLdIqUnique.exclusive
 (conj NpcDeepLdIqUnique.fresh
 (conj PipelineDestination.ordinary_kind
 (conj PipelineDestination.nonzero
 (conj PipelineDelivery.reduce
 (conj PipelineLink.supplied
 (conj PipelineArithmetic.delivered
 (conj ArithmeticRoute.lift
 (conj StqFastTypeQBHeldWideTime.replay
 (conj NpcDeepLdIntact.fresh
 (conj NpcDeepLdSample.origin
 (conj PipelineIssue.transfer
 (conj PipelineOccupancy.latest
 (conj NpcDeepBackHistory.retained
 (conj CsrPathRowHistory.retained
 (conj GprIqHistory.arrived
 (conj NpcDeepIqHistory.arrived
 (conj CsrPathIqPrepaid.earlier
 (conj CsrPathIqDependency.automatic
 (conj StqFastTypeQBHeldBound.release
 (conj PipelineFlow.checker
 (conj PipelineFlow.priority
 (conj PipelineLink.mask
 (conj PipelineLink.registers
 (conj PipelineSource.reduce
 (conj CsrPathIqDependency.resolve
 (conj StqFastTypeQBHeldPressure.reduce
 (conj NpcDeepLdIssue.reduce
 (conj NpcDeepLdFinish.reduce
 (conj NpcDeepLdDefer.clear
 (conj CsrPathIqRatAlign.history
 (conj CsrPathIqRatExact.exact_count
 (conj NpcDeepLdBrControl.reduce
 (conj NpcDeepLdBrControl.fresh
 (conj StqFastTypeQBHeldChecker.checker23
 (conj StqFastTypeQBHeldPacket.reduce
 (conj StqFastTypeQBHeldRefine.reduce
 (conj StqFastTypeQBHeldWalk.walk
 (conj CsrPathIqPoolCount.absent
 (conj GprOpTrace.sent
 (conj GprPositiveReplay.sent
 (conj StqFastTypeQBWidthSent.sent
 (conj PipelineControl.registers
 (conj PipelineJump.address
 (conj PipelineJump.commit
 (conj NpcDeepLdPolicy.reduce
 (conj CsrPathClassFlow.sent
 (conj PipelineControl.checker
 (conj PipelineControl.next
 (conj PipelineBranch.checker24
 (conj PipelineClass.control
 (conj PipelineNoWrite.checked
 (conj CsrPathIqVersion.sound
 (conj StqFastTypeQBFwdTight.reduce
 (conj NpcDeepLdFlow.controls
 (conj CsrPathIqReserved.secure
 (conj PipelineLoad.isolation
 (conj StqFastTypeQBFPacket.reduce
 (conj PipelineEnable.checker18
 (conj PipelineField.decode
 (conj PipelineField.rename
 (conj PipelineArithmetic.controls
 (conj PipelineArithmetic.result
 (conj PipelineWidth.zero23
 (conj StqFastTypeQBFResponse.status
 (conj StqFastTypeQBFChecker.field
 (conj CsrPathIqByRetire.read
 (conj CsrPathIqByAccount.resolve
 (conj PipelineActive.replay
 (conj PipelineValid.selected
 (conj FrontRetired.active
 (conj PipelineWidth.sources
 (conj CsrPathIqZeroRetire.coherent
 (conj NpcDeepPartGeneration.reduce
 (conj StqFastTypeQBDControl.zero
 (conj PipelineStore.checked
 (conj NpcDeepPartLoad.reduce
 (conj CsrPathPendingControl.exclusive
 (conj NpcDeepJalRecNext.reduce
 (conj StqFastTypeQBDChecker.field
 (conj FrontRetired.history
 (conj FrontRetired.pending
 (conj CsrPathPendingHold.blocked
 (conj FrontRetired.ends
 (conj PipelineWidth.checker23
 (conj PipelineWidth.checker22
 (conj PipelineOrderRob.before
 (conj CsrPathRefReach.retiring
 (conj StqFastTypeQBSingleChecker.field CheckerOnly.aligned))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Print Assumptions pipeline_checks.
EOF
rocq compile -q "${args[@]}" "$audit_dir/AuditPipeline.v"
```

将输出与 `scripts/huma_assumptions.py` 中的 `PRIMITIVES` 清单逐项比对。定理显式要求的轨迹和操作条件属于命题本身，要用 `Check` 或阅读声明核对。

### 整机拓扑和除法依赖

`python3 scripts/huma_order.py --check` 可比对整机拓扑的阶段表。去掉 `--check` 会重建该表。14 个分片独立核对输入、输出和逐页转移，Python 生成的提示不作为证明前提。除法依赖按 16 片核对，`python3 scripts/huma_div_check.py --emit DIR` 可以输出到单独目录再比较。更换电路后须重新验证所有分片和汇总定理。

并行复检由 `scripts/huma_schedule.py` 按历史耗时优先启动较慢的组。历史记录来自构建目录上一级的日志。没有记录时使用 Rocq 的编译耗时估计。分组、检查命令、缓存校验和错误处理由 `scripts/huma_validate.py` 负责，日志只影响调度顺序。运行 `python3 scripts/huma_schedule_test.py` 检查排序和验证器接口。
