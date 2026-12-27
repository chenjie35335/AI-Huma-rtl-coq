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
Module PtwDelivered.
Import PtwRetire PtwPage MatchDiagField MatchDiagTrace.
Definition reply src z :=
  flag src 159122=false ->
  word src 177165=translate (bitSlice z 65 97) (bitSlice z 0 32) (word src 160128).
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s := fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma history h k t u : chain env snaps j h k t -> PtwRetire.latest snaps t u ->
  WalkOrigin.carry (s t) (s j) i /\
  expected (s j) i = translate (bitSlice (word (s u) 329497) 65 97)
    (bitSlice (word (s u) 329497) 0 32) (word (s t) 160128).
Proof.
  intros (F & R & Q & N) (V & I & Tail).
  pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
  pose proof (WalkIqPte.delivered _ _ _ _ _ _ _ _ Prev B F R Q) as P.
  destruct (MatchFront.selected _ _ _ _ _ _ _ Prev F R) as [[K M] Z].
  pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
  destruct (WalkIqOrigin.decode _ _ _ _ _ Lk Q) as [T Y].
  assert (C:WalkOrigin.carry (s t) (s j) i).
  { destruct (Frame.at_edge _ _ _ _ (PtwPair.earlier _ _ _ _ L t ltac:(lia))) as [d H].
    destruct (WalkGroup.fields d (s t) H) as (VA & PPN & FT & _).
    destruct (WalkFtq.taps (s j) i B) as (A & G & X & _).
    assert (D:forall f,view (MatchDiagJoint.selected snaps j i) f=view (WalkGroup.source (s t)) f).
    { intro f. exact (eq_trans (f_equal (fun x=>view x f) Z) (Y f)). }
    pose proof (WalkFtq.history _ _ _ _ L) as U.
    split;[exact (eq_trans A (eq_trans (U Va) (eq_trans (D Va) VA)))|].
    split;[exact (eq_trans G (eq_trans (U Ppn) (eq_trans (D Ppn) PPN)))|].
    refine (eq_trans X _). exact (f_equal (fun v => v =? 1) (eq_trans (U Fault) (eq_trans (D Fault) FT))). }
  split;[exact C|].
  destruct (WalkIqLookup.from_iq _ _ _ _ _ Lk N Q) as (v & W & J & X & Rest & A).
  assert (v=u).
  { destruct (Nat.lt_trichotomy v u) as [U|[U|U]];[|exact U|].
    - pose proof (Rest u ltac:(lia)) as D. change (flag (s u) 158920=false) in D. change (flag (s u) 158920=true) in I. congruence.
    - pose proof (Tail v ltac:(lia)) as D. change (flag (s v) 158920=true) in J. change (flag (s v) 158920=false) in D. congruence. }
  subst v. destruct A as (_ & _ & _ & _ & E & D).
  unfold expected. rewrite (proj1 C).
  rewrite <- (PtwRecords.sub _ 32 64 ltac:(lia) ltac:(lia)), <- (PtwRecords.sub _ 0 32 ltac:(lia) ltac:(lia)).
  change (StqWrite.cut (fetch (s j) i) 0 130=word (s t) 177166) in P.
  rewrite P. exact (f_equal2 (fun r l=>translate r l (word (s t) 160128)) E D).
Qed.
Definition origin :=
  enabled_i (s (S j))=true ->
  exists h k t u v, chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    PtwItlb.source snaps u v /\ matching_itlb snaps j v /\ reply (s t) (PtwAligned.packet (s v) true).
Definition bare :=
  enabled_i (s (S j))=false -> FetchValid.fault (s j) i=false ->
  page (s j) i=bitSlice (WalkPa.base (s j) i) 12 32.
Lemma page_result : origin -> bare -> match_page (s j) (s (S j)) i.
Proof.
  intros O B F. destruct (enabled_i (s (S j))) eqn:I;[|exact (B I F)].
  destruct (O I) as (h & k & t & u & v & C & T & V & M & R).
  destruct (history h k t u C T) as [[A [P X]] Y].
  destruct (PtwRetire.routed _ _ _ _ L h k t u C T) as [J _].
  destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(destruct T;lia) V) as [_ [_ E]].
  change (word (s u) 329497=PtwAligned.packet (s v) true) in E.
  rewrite Y,E. unfold page. rewrite P. apply R. exact (eq_trans (eq_sym X) F).
Qed.
Theorem records :
  Priority.event (env j) (env (S j)) (s j) i -> WalkFtq.guards (s j) i ->
  PtwRecords.path snaps j i false -> origin -> bare ->
  negb (FetchValid.fault (s j) i)=WalkGate.ok (s (S j)) ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
  intros E G D O B F. apply (PtwItlb.records _ _ _ _ L). split;[exact D|]. split.
  - intro I. destruct (O I) as (h & k & t & u & v & C & T & V & M & _).
    exists h,k,t,u,v. exact (conj C (conj T (conj V M))).
  - exact (PtwPage.result _ _ _ _ L E G F (page_result O B)).
Qed.
End Run.
End PtwDelivered.
