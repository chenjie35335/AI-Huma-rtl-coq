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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount.
From Huma Require Import HumaDutPtabCredit.
Module PtabIssue.
Import PtabCredit.
Lemma pins d st : observed d st ->
 PtabCount.push st=(r1 st && negb (PtabCount.clear st)) /\
 flag st 172921=(r0 st && negb (PtabCount.clear st) && negb (flag st 168218)).
Proof.
 intro H. pose proof (PtabCount.clearing _ _ H) as E.
 pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) E) as N.
 pose proof (RobGrant.logical_not _ _ H 158765 57 318 158743 _ ltac:(vm_compute;reflexivity) E) as M.
 pose proof (CsrIrq.land _ _ H 168205 96 139 262258 172945 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 262258 867 448 ltac:(vm_compute;auto)) N) as A.
 pose proof (CsrIrq.land _ _ H 158766 105 632 168205 158765 _ _ ltac:(vm_compute;reflexivity) A M) as Y.
 pose proof (RobGrant.logical_not _ _ H 172918 57 324 158743 _ ltac:(vm_compute;reflexivity) E) as X.
 pose proof (RobGrant.logical_not _ _ H 172920 339 849 168218 _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 168218 335 492 ltac:(vm_compute;auto))) as D.
 pose proof (CsrIrq.land _ _ H 172919 96 137 262162 172918 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 262162 867 352 ltac:(vm_compute;auto)) X) as B.
 pose proof (CsrIrq.land _ _ H 172921 343 688 172919 172920 _ _ ltac:(vm_compute;reflexivity) B D) as V.
 split;[|exact (ReadRoute.bit_value _ _ _ _ V)].
 unfold PtabCount.push,r1. rewrite (ReadRoute.bit_value _ _ _ _ Y).
 destruct (PtabCount.clear st);rewrite ?andb_false_r,?andb_true_r;reflexivity.
Qed.
Lemma blocked d st : observed d st -> used st=15 -> PtabCount.clear st=false -> flag st 168251=false.
Proof.
 intros H T E.
 pose proof (tap_bit _ _ H 158763 105 647 ltac:(vm_compute;auto)) as A.
 pose proof (CsrIrq.land _ _ H 168241 110 151 158763 168240 _ _ ltac:(vm_compute;reflexivity) A
  (stalled _ _ H T)) as B.
 pose proof (RobGrant.logical_not _ _ H 168248 115 246 168241 _ ltac:(vm_compute;reflexivity) B) as C.
 pose proof (CsrIrq.land _ _ H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 168246 356 420 ltac:(vm_compute;auto)) A) as D.
 pose proof (CsrIrq.land _ _ H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity) D C) as F.
 pose proof (CsrIrq.land _ _ H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity) A
   (PtabCount.clearing _ _ H)) as G.
 pose proof (CsrIrq.lor _ _ H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) F G) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ R),E. destruct (flag st 158763),(flag st 168246);reflexivity.
Qed.
End PtabIssue.
