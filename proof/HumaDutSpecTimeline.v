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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap HumaDutSpecBank HumaDutSpecSwitch HumaDutMoveSample
 HumaDutStateNextBundlePins HumaDutStateNextTimeline HumaDutStateNextTag HumaDutMatchFtqLogic.
Module SpecTimeline.
Import SpecMap StateNextStep StateNextInput StateNextTimeline StateNextRat.
Definition allocation st m:=if elim st m then bypass st m else alloc st m.
Lemma source d st m:observed d st -> (m<8)%nat -> fresh_tag st m=allocation st m.
Proof.
 intros H I. destruct (ports_ok _ I) as (F & M & A & B & X & Y).
 exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ X ltac:(lia)
    (tap_bit _ _ H _ _ _ M) (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B))).
Qed.
Definition event env (s:nat->IFF) r j :=
 let st:=fst (s j) in
 if flag st PhysicalGuard.running then
  if flag st 89879 then Some (if r =? 0 then rename st 0 else last_tag env s r j)
  else if flag st 236994 then Some (SpecSwitch.restored st r)
  else option_map (allocation st) (grant st r)
 else Some r.
Definition history env s r j :=latest (event env s r) (fun z=>z) r (newest (S j)).
Lemma at_zero start env s:
 DutTrace.legal start env s 0 -> flag (fst (s 0%nat)) PhysicalGuard.running=false.
Proof.
 intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A _]]].
 destruct L as (m & ins & outs & rows & M & D & O1 & R & S0 & [_ T] & _).
 destruct (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) T)) as [_ P].
 unfold flag,word. now rewrite P.
Qed.
Lemma reset_value r:0<=r<32 -> SpecSwitch.slice StateNextBundlePins.reset_map r=r.
Proof.
 intro B. destruct (Z.eq_dec r 0) as [->|N];[reflexivity|].
 destruct (proj1 (all_registers r) ltac:(lia)) as [y [Y R]].
 rewrite <-R. exact (initial_tag _ Y).
Qed.
Theorem replay start env s r j :
 DutTrace.legal start env s (S j) -> 0<=r<32 ->
 MoveSample.map_at (fst (s j)) r=history env s r j.
Proof.
 intros L B.
 induction j as [|j IH].
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (SpecSwitch.select _ _ _ _ (Z.to_nat r) P ltac:(lia)) as A.
   rewrite Z2Nat.id in A by lia. rewrite A. unfold history. cbn [newest latest]. unfold event.
   rewrite (at_zero _ _ _ P). exact (reset_value _ B).
 - pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
   pose proof (SpecSwitch.select _ _ _ _ (Z.to_nat r) P ltac:(lia)) as A.
   rewrite Z2Nat.id in A by lia. rewrite A.
   unfold history at 1. cbn [newest latest]. fold (history env s r j).
   unfold event. destruct (flag _ PhysicalGuard.running).
   2:exact (reset_value _ B).
   destruct (flag _ 89879).
   { destruct (r =? 0) eqn:Zero.
     - apply Z.eqb_eq in Zero. now subst.
     - apply Z.eqb_neq in Zero. destruct (proj1 (all_registers r) ltac:(lia)) as [y [Y R]].
       rewrite <-R,<- (physical_next _ _ _ _ _ L Y). exact (tag _ _ _ _ _ L Y). }
   destruct (flag _ 236994);[reflexivity|].
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite (SpecBank.normal _ _ (Z.to_nat r) H ltac:(lia)),Z2Nat.id by lia.
   destruct (grant _ _) as [m|] eqn:G.
   + apply find_some in G as [InM _]. cbn [newest In] in InM. apply (source _ _ _ H). intuition lia.
   + destruct (DutEdge.at_edge _ _ _ _ P) as [e [F U]].
     pose proof (Capture.capture _ _ _ F U _ _ _ (MoveSample.mapff (Z.to_nat r) ltac:(lia))) as M.
     rewrite Z2Nat.id in M by lia. exact (eq_trans M IH).
Qed.
End SpecTimeline.
