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
From Huma Require Import HumaDutPtwNextRetire HumaDutPtwNextRecent HumaDutPtwNextEnable
  HumaDutPtwNextWrite HumaDutPtwNextArray.
Module PtwItlb.
Import PtwRecords PtwRetire.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s := fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
(* Both hit and forwarding paths identify an earlier PTW transaction by
   hardware selectors. The translation tags must agree with the query
   made by the retiring instruction; no data equality is assumed. *)
Definition source u v :=
  (PtwDirect.bypassed (s u)=true /\ v=u) \/
  exists q, PtwRecent.cached snaps u q v.
Definition origin :=
  request (s (S j)) true=true ->
  exists h k t u v, chain env snaps j h k t /\ latest snaps t u /\
    source u v /\ matching_itlb snaps j v.
Definition contract :=
  PtwRecords.path snaps j i false /\ origin /\ fetch_result (s j) (s (S j)) i.
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma delivered u v : (0<u<=j)%nat -> source u v ->
  (0<v<=u)%nat /\ PtwValid.ready (s v) (cust true)=true /\
  word (s u) 329497=PtwAligned.packet (s v) true.
Proof.
  intros B X. pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
  destruct X as [[D ->]|[q Q]].
  - split;[lia|exact (PtwBypass.lookup _ _ _ _ Lu D)].
  - pose proof (PtwRecent.carried _ _ _ _ _ _ Lu Q) as E.
    destruct Q as (_ & _ & _ & V & W & _).
    split;[lia|]. split;[|exact E].
    apply (PtwEnable.enabled _ _ _ _ (PtwPair.earlier _ _ _ _ Lu v ltac:(lia))).
    exact (proj1 (proj1 (andb_true_iff _ _) W)).
Qed.
Lemma path : origin -> PtwRecords.path snaps j i true.
Proof.
  intros O A. destruct (O A) as (h & k & t & u & v & C & M & Y & R).
  destruct (PtwRetire.routed _ _ _ _ L _ _ _ _ C M) as (J & _ & Z).
  destruct (delivered u v ltac:(destruct M as [N _];lia) Y) as (K & V & E).
  destruct v as [|v];[lia|]. exists v. split;[lia|]. split;[exact V|]. split;[exact R|].
  unfold s in E. rewrite E in Z. exact Z.
Qed.
Theorem records : contract -> WalkMode.records (s j) (s (S j)) i.
Proof.
  intros (D & I & F). exact (PtwRecords.records _ _ _ _ L (conj D (conj (path I) F))).
Qed.
End Run.
End PtwItlb.
