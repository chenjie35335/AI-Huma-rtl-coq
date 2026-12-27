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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBNow HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQCutTag HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBCpRead HumaDutStqFastTypeQBUnion.
From Huma Require Import HumaDutStqFastTypeQBCpPins HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQBCpLatch HumaDutStqFastTypeQBCpWrite HumaDutNpcDeepBackLeast.
Module StqFastTypeQBCpEnable.
Import ExLoadBits StqFastTypeQBCpRead StqFastTypeQBCpPins StqFastTypeQBCpLatch StqFastTypeQBCpWrite.
Section Enable.
Context {d st} (H:observed d st) (j:nat) (J:(j<31)%nat).
Lemma packed : models d st 8 (tree j) (fun i=>choose st j (Z.to_nat i)).
Proof.
 assert (F:forall i,(i<8)%nat -> Select.good d st 1 (send i j) (Z.b2z (choose st j i))).
 { intros i I. split;[destruct (choose _ _ _);cbn;lia|exact (chosen H j J i I)]. }
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 exists z. split;[exact E|]. intros i I.
 assert (A:nth_error [Z.b2z (choose st j 7);Z.b2z (choose st j 6);Z.b2z (choose st j 5);Z.b2z (choose st j 4);
  Z.b2z (choose st j 3);Z.b2z (choose st j 2);Z.b2z (choose st j 1);Z.b2z (choose st j 0)] (7-Z.to_nat i)
   =Some (Z.b2z (choose st j (Z.to_nat i)))).
 { assert (L:(Z.to_nat i<8)%nat) by lia. revert L. generalize (Z.to_nat i). intro n.
   do 8 (destruct n;[reflexivity|]);lia. }
 pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as W.
 replace (0+8*1-(Z.of_nat (7-Z.to_nat i)+1)*1) with i in W by lia.
 rewrite W. destruct (choose st j (Z.to_nat i));reflexivity.
Qed.
Definition active st j:=exists i,(i<8)%nat /\ choose st j i=true.
Lemma route : exists b,PhysicalGuard.read d st (id (ctl j)) b /\ (b=true <-> active st j).
Proof.
 destruct packed as [z [V B]]. exists (negb (z mod 2^8 =? 0)). split.
 - apply (compute _ _ H _ _ _ _ _ _ (proj1 (pins _ J))).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 2^8 =? 0))))) =
    value 1 (Z.b2z (negb (z mod 2^8 =? 0)))).
   destruct (z mod 2^8 =? 0);reflexivity.
 - rewrite Bool.negb_true_iff,Z.eqb_neq. split.
   + intros X. destruct (NpcDeepBackLeast.first z 8 X) as (i&I&F&_). exists i. split;[exact I|].
     specialize (B (Z.of_nat i) ltac:(lia)). rewrite Nat2Z.id in B. exact (eq_trans (eq_sym B) F).
   + intros [i [I F]] X. specialize (B (Z.of_nat i) ltac:(lia)). rewrite Nat2Z.id,F in B.
     unfold test in B. rewrite <- (Z.mod_pow2_bits_low z 8 (Z.of_nat i)) in B by lia.
     rewrite X,Z.bits_0 in B. discriminate.
Qed.
End Enable.
End StqFastTypeQBCpEnable.
