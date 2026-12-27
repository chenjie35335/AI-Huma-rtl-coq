From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextCache.
Import PtwCache.
From Huma Require Import HumaDutPtwNextWays.
Import PtwWays.
From Huma Require Import HumaDutPtwNextStages0 HumaDutPtwNextStages1 HumaDutPtwNextStages2 HumaDutPtwNextStages3 HumaDutPtwNextStages4 HumaDutPtwNextStages5 HumaDutPtwNextStages6 HumaDutPtwNextStages7.
Module PtwRows.
Lemma valid : ok ways.
Proof.
  apply (PtwWays.append _ _ ptw_block0).
  apply (PtwWays.append _ _ ptw_block1).
  apply (PtwWays.append _ _ ptw_block2).
  apply (PtwWays.append _ _ ptw_block3).
  apply (PtwWays.append _ _ ptw_block4).
  apply (PtwWays.append _ _ ptw_block5).
  apply (PtwWays.append _ _ ptw_block6).
  apply (PtwWays.append _ _ ptw_block7).
  exact I.
Qed.
Definition hit st := selected st ways.
Theorem cached start env snaps k :
  DutTrace.legal start env snaps k ->
  let st:=fst (snaps k) in
  flag st 177151=true -> flag st 177152=false ->
  word st 329497=selected_word st (hit st).
Proof.
  intros L st X Y. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  exact (lookup _ _ H U ways X Y eq_refl valid).
Qed.
End PtwRows.
