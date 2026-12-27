From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
Import MatchFtqMask.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutFtqPcBank.
From Huma Require Import HumaDutNpcDeepMask.
From Huma Require Import HumaDutNpcDeepBus.
Module NpcDeepStages.
Import FtqPcBank NpcDeepBus.
Definition stages := [
  Stage (L 131233 105 123) (L 131238 109 914) (L 173519 336 1) (L 131241 340 0);
  Stage (L 131262 105 124) (L 131264 109 915) (L 173529 325 862) (L 131272 343 689);
  Stage (L 131308 105 125) (L 131316 109 916) (L 173540 325 863) (L 131324 346 746);
  Stage (L 131337 105 126) (L 131343 109 917) (L 173550 325 864) (L 131350 349 1);
  Stage (L 131368 105 127) (L 131377 109 918) (L 173561 325 865) (L 131385 353 0);
  Stage (L 131413 105 128) (L 131418 109 919) (L 173571 325 866) (L 131428 355 595);
  Stage (L 131473 105 129) (L 131476 109 920) (L 173582 325 867) (L 131477 357 0);
  Stage (L 131513 105 130) (L 131520 109 921) (L 173592 325 868) (L 131529 357 424)].
Lemma checked : chain stages vector.
Proof. cbn [chain stages]. unfold valid. repeat match goal with |- _ /\ _ => split end; vm_compute;repeat split. Qed.
End NpcDeepStages.
