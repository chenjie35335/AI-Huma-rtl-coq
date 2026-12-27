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
From Huma Require Import HumaDutPtabCredit HumaDutPtabCount.
Module FaCount.
Import PtabCredit MatchDecodeBus.
Definition size st:=word st 260572.
Definition push st:=flag st 158764.
Definition take st:=flag st 160230.
Definition drop st:=flag st 160234.
Definition count st:=((if PtabCount.clear st then 0 else size st)-Z.b2z (drop st)+Z.b2z (push st)-Z.b2z (take st)) mod 32.
Lemma next d st : observed d st ->
 good d st 5 (node 160237) (count st).
Proof.
 intro H.
 pose proof (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto)) as N.
 pose proof (mux _ _ H 160231 57 321 5 158743 (RV.lit 5 0) (node 260572) _ 0 _
   ltac:(vm_compute;reflexivity) ltac:(lia) (PtabCount.clearing _ _ H) ltac:(split;[lia|reflexivity]) N) as C.
 pose proof (FrontCount.step d st H 5 160235 348 795 160231 160234 _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) C
   (tap_bit _ _ H 160234 346 744 ltac:(vm_compute;auto))) as K.
 pose proof (FrontCount.step d st H 5 160236 361 6 160235 158764 _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) K
   (tap_bit _ _ H 158764 360 170 ltac:(vm_compute;auto))) as M.
 pose proof (FrontCount.step d st H 5 160237 365 303 160236 160230 _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) M
   (tap_bit _ _ H 160230 356 419 ltac:(vm_compute;auto))) as U.
 change (good d st 5 (node 160237) ((((((if PtabCount.clear st then 0 else size st)-Z.b2z (drop st)) mod 32+
     Z.b2z (push st)) mod 32)-Z.b2z (take st)) mod 32)) in U.
 rewrite Z.add_mod_idemp_l,Zminus_mod_idemp_l in U by lia. exact U.
Qed.
Theorem transition init env s j :
 DutTrace.legal init env s (S j) ->
 size (fst(s (S j)))=(if powered (env j) then count (fst(s j)) else 0).
Proof.
 intro L. destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G Y]].
 refine (eq_trans _ (FrontCountEdge.reset_mux _ _ 329616 378 377 5 160237 _ _ H ltac:(lia)
    ltac:(vm_compute;reflexivity) B (next d _ H) ltac:(auto))).
 exact (Capture.capture _ _ _ G Y 5 (Tap 260572 5 None 866 9) (Tap 329616 5 None 378 377)
    ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End FaCount.
