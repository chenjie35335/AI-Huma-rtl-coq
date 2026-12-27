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
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
Module PtwFetch.
Lemma fault d st mode : observed d st -> effective st true=PA.mode_code mode ->
  flag st 160041 = denied st true PA.Fetch mode.
Proof.
  intros H P. change (word st 235493=PA.mode_code mode) in P.
  pose proof (one _ _ H 271564 8 874 312 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as X.
  pose proof (one _ _ H 271564 8 874 312 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as U.
  pose proof (one _ _ H 271564 8 874 312 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as A.
  pose proof (invert _ _ H 160025 14 318 (tap_expr 1 (Tap 271564 8 (Some 3) 874 312)) _ ltac:(vm_compute;reflexivity) X) as NX.
  pose proof (invert _ _ H 160029 14 321 (tap_expr 1 (Tap 271564 8 (Some 4) 874 312)) _ ltac:(vm_compute;reflexivity) U) as NU.
  pose proof (invert _ _ H 160035 14 322 (tap_expr 1 (Tap 271564 8 (Some 6) 874 312)) _ ltac:(vm_compute;reflexivity) A) as NA.
  pose proof (zero _ _ H 160028 8 901 235493 848 852 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)) as Us.
  pose proof (equal _ _ H 160032 8 902 2 (node 235493) (RV.lit 2 1) _ 1 ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Su.
  pose proof (land _ _ H 160030 58 132 (node 160028) (node 160029) _ _ ltac:(vm_compute;reflexivity) Us NU) as GU.
  pose proof (lor _ _ H 160031 96 187 (node 160025) (node 160030) _ _ ltac:(vm_compute;reflexivity) NX GU) as Y.
  pose proof (land _ _ H 160033 32 420 (node 160032) (tap_expr 1 (Tap 271564 8 (Some 4) 874 312))
    _ _ ltac:(vm_compute;reflexivity) Su U) as GS.
  pose proof (lor _ _ H 160034 105 673 (node 160031) (node 160033) _ _ ltac:(vm_compute;reflexivity) Y GS) as Z0.
  pose proof (lor _ _ H 160036 110 170 (node 160034) (node 160035) _ _ ltac:(vm_compute;reflexivity) Z0 NA) as F.
  pose proof (invert _ _ H 160039 115 268 (node 160036) _ ltac:(vm_compute;reflexivity) F) as N.
  pose proof (invert _ _ H 160040 119 293 (node 160039) _ ltac:(vm_compute;reflexivity) N) as N0.
  pose proof (lor _ _ H 160041 122 282 (node 271559) (node 160040) _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 271559 874 307 ltac:(vm_compute;auto)) N0) as V.
  rewrite (ReadRoute.bit_value _ _ _ _ V),P.
  unfold denied,allowed,PA.permitted. change (saved st true Perm) with (word st 271564).
  change (saved st true Fault =? 1) with (flag st 271559).
  destruct mode;cbn [PA.mode_code Z.eqb Pos.eqb];btauto.
Qed.
Theorem result start env snaps j mode :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in
  PtwValid.ready st PtwValid.inst_c=true -> effective st true=PA.mode_code mode ->
  flag st 160041=expected st true PA.Fetch mode.
Proof.
  intros L st R M. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (eq_trans (fault _ _ _ H M) (proj2 (permission _ _ _ _ true PA.Fetch mode L R))).
Qed.
End PtwFetch.
