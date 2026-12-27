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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutWalkNextPa HumaDutPtwNextQuery HumaDutPtwNextPair HumaDutStqWrite.
Import PtwQuery.
From Huma Require Import HumaDutPtwNextRecords HumaDutPtwNextBypass HumaDutPtwNextDirect
  HumaDutWalkNextIqOrigin HumaDutWalkNextIqPte HumaDutWalkNextIqLookup HumaDutWalkNextIqSaved
  HumaDutMatchFtqOrigin HumaDutMatchFtqRead HumaDutMatchFront.
From Huma Require Import HumaDutPtwNextRetire.
From Huma Require Import HumaDutPtwNextPage HumaDutWalkNextBareFtq
  HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutPtwNextItlb HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchDiagField.
From Huma Require Import HumaDutPtwNextLookup HumaDutPtwNextLookupValid HumaDutPtwNextDelivered
  HumaDutWalkNextBare HumaDutWalkNextBareIdle.
Module PtwLookupRecords.
Import PtwRetire.
Lemma tag d st : observed d st -> word st 158937 = bitSlice (WalkIdle.req st) 12 32.
Proof.
  intro H.
  pose proof (tap_bit _ _ H 261672 866 1109 ltac:(vm_compute;auto)) as R.
  pose proof (good_tap d st H 20 (Tap 261671 32 (Some 12) 866 1108) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as P.
  pose proof (good_tap d st H 20 (Tap 160228 32 (Some 12) 105 686) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  pose proof (mux d st H 158937 110 171 20 261672
    (tap_expr 20 (Tap 261671 32 (Some 12) 866 1108)) (tap_expr 20 (Tap 160228 32 (Some 12) 105 686))
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R P Q) as A.
  rewrite (WalkBare.measured _ _ H 158937 20 110 171 _ ltac:(vm_compute;auto) A).
  unfold WalkIdle.req. destruct (flag st 261672);reflexivity.
Qed.
Definition translated src z :=
  flag src 160122=false ->
    bitSlice (word src 329866) 12 32=PtwPage.translate (bitSlice z 65 97) (bitSlice z 0 32) (WalkIdle.req src).
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition contract :=
  WalkFtq.guards (s j) i /\ PtwRecords.path snaps j i false /\
  exists h k t u, chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if enabled_i (s (S j)) then
       negb (flag (s u) 160122)=flag (s (S j)) 209065 /\
       exists v, PtwItlb.source snaps u v /\ matching_itlb snaps j v /\
        translated (s u) (PtwAligned.packet (s v) true)
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Theorem records :
  Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
  intros E (G & D & h & k & t & u & C & N & O).
  destruct (PtwDelivered.history _ _ _ _ L h k t u C N) as [[A [P X]] Y].
  destruct (PtwRetire.routed _ _ _ _ L h k t u C N) as [U [V _]].
  destruct C as (F & R & Q & T).
  destruct (MatchFront.selected _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) F R) as [[K M] Z].
  pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
  pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ Lk Q)) as J.
  pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
  pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Q) as W.
  destruct (PtwLookupValid.valid _ _ _ _ _ Lt W N) as [_ B].
  assert (H:FetchValid.fault (s j) i=flag (s u) 160122) by exact (eq_trans X B).
  apply (PtwDelivered.records _ _ _ _ L E G D).
  - intro I. change (enabled_i (s (S j))=true) in I. rewrite I in O.
    destruct O as [_ [v [S0 [M0 P0]]]].
    exists h,k,t,u,v. split;[exact (conj F (conj R (conj Q T)))|].
    split;[exact N|]. split;[exact S0|]. split;[exact M0|].
    exact (PtwLookupValid.reply _ _ _ _ _ _ Lt W N P0).
  - intros I _. change (enabled_i (s (S j))=false) in I. rewrite I in O.
    destruct (Frame.at_edge _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia))) as [a H0].
    destruct (PtwLookup.delivered _ _ _ _ _ Lt W N) as [X0 Y0].
    pose proof (proj1 (WalkBare.response a (s u) H0 V O)) as P0.
    change (PtwPage.page (s j) i=bitSlice (WalkPa.base (s j) i) 12 32).
    exact (eq_trans P (eq_trans Y0 (eq_trans P0 (eq_trans (tag _ _ H0)
      (f_equal (fun v=>bitSlice v 12 32) (eq_sym (eq_trans A X0))))))).
  - change (negb (FetchValid.fault (s j) i)=WalkGate.ok (s (S j))).
    rewrite H. unfold WalkGate.ok. destruct (enabled_i (s (S j)));[exact (proj1 O)|].
    destruct (Frame.at_edge _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia))) as [a H0].
    rewrite (proj1 (proj2 (WalkBare.response a (s u) H0 V O))). reflexivity.
Qed.
End Run.
End PtwLookupRecords.
