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
From Huma Require Import HumaDutSpecSnapshot.
From Huma Require Import HumaDutMoveSample HumaDutMatchDecodeBus HumaDutMatchFtqLogic.
From Huma Require Import HumaDutSpecRegister.
Import SpecRegister.
From Huma Require Import HumaDutSpecClock HumaDutSpecSave0 HumaDutSpecSave1 HumaDutSpecSave2 HumaDutSpecSave3
 HumaDutSpecRestore HumaDutSpecWire HumaDutSpecSwitch HumaDutSpecPins HumaDutWbRobRetained HumaDutSpecAnchor HumaDutStateNextTimeline.
Module SpecCheckpoint.
Import SpecSnapshot SpecClock.
Lemma checked i:(i<32)%nat -> SpecRegister.wired i.
Proof.
 intro B. assert (F:Forall SpecRegister.wired (seq 0 32)).
 { change (Forall SpecRegister.wired (seq 0 8++seq 8 8++seq 16 8++seq 24 8)%list).
   rewrite !Forall_app. exact (conj save_checked0 (conj save_checked1 (conj save_checked2 save_checked3))). }
 apply (proj1 (Forall_forall _ _) F i). apply in_seq. lia.
Qed.
Definition event (env:nat->State) (s:nat->IFF) i t :=
 let st:=fst (s t) in if MatchDecodeBus.powered (env t) then
  if flag st (id (enable (row i))) then Some (word st (id (payload (row i)))) else None
 else Some 0.
Definition history env s i q :=
 latest (event env s i) (fun x=>x) 0 (StateNextStep.newest q).
Definition number st:=Z.to_nat (word st 236989).
Definition restored env s q r :=
 SpecSwitch.slice (bitSlice (history env s (number (fst (s q))) q) 0 231) r.
Theorem content start env s i q:
 DutTrace.legal start env s (S q) -> (i<32)%nat ->
 old (fst (s (S q))) i=history env s i (S q).
Proof.
 intros L B. induction q as [|q IH].
 - rewrite (tick _ _ _ _ _ L B (checked _ B)). unfold history.
   cbn [StateNextStep.newest latest]. unfold event,MatchDecodeBus.powered,flag,word.
   destruct L as (m&ins&outs&rows&M&D&O1&R&S0&[_ T]&_). change (sfind 2 (env O)=value 1 0) in T. rewrite T. reflexivity.
 - rewrite (tick _ _ _ _ _ L B (checked _ B)). unfold history.
   cbn [StateNextStep.newest latest]. unfold event at 1. unfold SpecClock.next.
   destruct (MatchDecodeBus.powered _);[|reflexivity].
   destruct (flag _ _);[reflexivity|exact (IH (DutEdge.previous _ _ _ _ L))].
Qed.
Theorem lookup start env s q r:
 DutTrace.legal start env s (S q) ->
 SpecSwitch.restored (fst (s (S q))) r=restored env s (S q) r.
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (SpecRestore.lookup _ _ H SpecWire.correct) as T.
 pose proof (proj1 (SpecRestore.address _ _ H)) as B.
 change (0<=word (fst (s (S q))) 236989<32) in B.
 pose proof (content _ _ _ (number (fst (s (S q)))) _ L ltac:(unfold number;lia)) as C.
 unfold SpecSwitch.restored,SpecPins.checkpoint,pick,restored. cbn [offset key].
 rewrite <-C. unfold old,number. rewrite T. reflexivity.
Qed.
Definition saved env s q r a :=
 let i:=number (fst (s q)) in
 exists t, (t<q)%nat /\ MatchDecodeBus.powered (env t)=true /\
 flag (fst (s t)) (id (enable (row i)))=true /\
 (forall u,(t<u<q)%nat -> event env s i u=None) /\
 SpecSwitch.slice (bitSlice (word (fst (s t)) (id (payload (row i)))) 0 231) r=a.
Lemma latest_save env s i q t z :
 (t<q)%nat -> event env s i t=Some z ->
 (forall u,(t<u<q)%nat -> event env s i u=None) -> history env s i q=z.
Proof.
 induction q as [|q IH];intros B T N;[lia|].
 change (match event env s i q with Some v=>v | None=>history env s i q end=z).
 destruct (Nat.eq_dec q t) as [->|D];[now rewrite T|].
 rewrite (N q ltac:(lia)). apply IH;[lia|exact T|]. intros u U. apply N;lia.
Qed.
Lemma restore start env s q r a:
 DutTrace.legal start env s q -> saved env s q r a ->
 SpecSwitch.restored (fst (s q)) r=a.
Proof.
 intros L (t&B&R&F&N&V). destruct q as [|q];[lia|].
 rewrite (lookup _ _ _ _ _ L). unfold restored.
 assert (W:event env s (number (fst (s (S q)))) t=
   Some (word (fst (s t)) (id (payload (row (number (fst (s (S q))))))))).
 { unfold event. cbv zeta. rewrite R. cbn beta iota. destruct (flag (fst (s t)) (id (enable (row (number (fst (s (S q)))))))) eqn:J;[reflexivity|]. exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym F) J)). }
 rewrite (latest_save _ _ _ _ _ _ B W N). exact V.
Qed.
End SpecCheckpoint.
