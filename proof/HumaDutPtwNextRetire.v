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
Module PtwRetire.
Import PtwRecords.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s := fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition latest t u :=
  (0<u<=t)%nat /\ flag (s u) 158920=true /\
  (forall m, (u<m<=t)%nat -> flag (s m) 158920=false).
Definition chain h k t :=
  MatchFtqOrigin.last_write snaps j (MatchFtqRead.ftq (s j) i) h /\
  MatchFront.source env snaps h=Some k /\
  WalkIqOrigin.source snaps k=Some t /\ (0<t)%nat.
Definition matching_itlb u :=
  matching (s (S j)) true (stored_r (s u) true) (stored_v (s u) true) (PtwAligned.packet (s u) true).
(* A walk response forwarded by the ITLB is selected by the physical
   machine's bypass controls. No packet or response-valid hypothesis. *)
Definition direct :=
  request (s (S j)) true=true ->
  exists h k t u, chain h k t /\ latest t u /\
    PtwDirect.bypassed (s u)=true /\ matching_itlb u.
Definition contract :=
  PtwRecords.path snaps j i false /\ direct /\ fetch_result (s j) (s (S j)) i.
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma routed h k t u :
  chain h k t -> latest t u ->
  (u<=j)%nat /\ flag (s u) 160114=true /\ fetch_link (WalkNext.fetch (s j) i) (word (s u) 329497).
Proof.
  intros (F & R & Q & N) (V & I & Tail).
  pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  pose proof (WalkIqPte.delivered _ _ _ _ _ _ _ _ Prev (proj1 (Slots.on_trace _ _ _ _ L)) F R Q) as P.
  destruct (MatchFront.selected _ _ _ _ _ _ _ Prev F R) as [[K M] _].
  pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
  pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ Lk Q)) as T.
  destruct (WalkIqLookup.from_iq _ _ _ _ _ Lk N Q) as (v & W & J & X & Rest & A).
  assert (v=u).
  { destruct (Nat.lt_trichotomy v u) as [U|[U|U]];[|exact U|].
    - pose proof (Rest u ltac:(lia)) as B. change (flag (s u) 158920=false) in B. congruence.
    - pose proof (Tail v ltac:(lia)) as B. change (flag (s v) 158920=true) in J. congruence. }
  subst v. split;[lia|]. split;[exact X|]. apply (via _ _ _ P).
  destruct A as (A & B & C & D & E & _). exact (conj A (conj B (conj C (conj D E)))).
Qed.
Lemma fetch_direct : direct -> PtwRecords.path snaps j i true.
Proof.
  intros D Ask. destruct (D Ask) as (h & k & t & u & C & Latest & B & T).
  destruct (routed _ _ _ _ C Latest) as [J [_ Z]].
  destruct (PtwBypass.lookup _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia)) B) as [V R].
  destruct u as [|u];[destruct Latest;lia|]. exists u. split;[exact J|].
  split;[exact V|]. split;[exact T|]. fold (s (S u)) in R. rewrite R in Z. exact Z.
Qed.
Theorem records : contract -> WalkMode.records (s j) (s (S j)) i.
Proof.
  intros (D & I & F). exact (PtwRecords.records _ _ _ _ L (conj D (conj (fetch_direct I) F))).
Qed.
End Run.
End PtwRetire.
