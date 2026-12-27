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
From Huma Require Import HumaDutPtwNextLookupAccess HumaDutPtwNextAccess HumaDutPtwNextTranslated
  HumaDutPtwNextRecent HumaDutPtwNextCanonical HumaDutPtwNextLookupRecords HumaDutPtwNextSelect
  HumaDutStq HumaDutReadRoute HumaDutReadTree.
Module PtwIwalk.
Import PtwRetire PtwAccess.
Lemma forwarding d st : observed d st -> flag st 177151=true -> flag st 160006=true ->
  PtwDirect.bypassed st=true.
Proof.
  intros H P F.
  pose proof (CsrIrq.lor _ _ H 177152 393 171 160006 329870 _ _ ltac:(vm_compute;reflexivity)
     (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto))
     (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as N.
  unfold PtwDirect.bypassed. rewrite (ReadRoute.bit_value _ _ _ _ N),P,F. reflexivity.
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition source u v :=
  (flag (s u) 177151=true /\ flag (s u) 160006=true /\ v=u) \/
  ((exists q, PtwRecent.cached snaps u q v) /\ flag (s u) 159860=true /\
    PtwTranslated.carried (s u) (s v)).
Definition contract :=
  WalkFtq.guards (s j) i /\ PtwRecords.path snaps j i false /\
  exists h k t u, chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if enabled_i (s (S j)) then
       exists mode v, effective (s u) true=PA.mode_code mode /\ source u v /\ matching_itlb snaps j v /\
          negb (expected (s v) true PA.Fetch mode)=flag (s (S j)) 209065
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma route d u v : observed d (s u) -> source u v ->
  PtwItlb.source snaps u v /\ PtwSelect.valid (s u) /\ PtwTranslated.carried (s u) (s v).
Proof.
  intros H [(P & F & ->)|([q Q] & A & C)].
  - split;[left;exact (conj (forwarding _ _ H P F) eq_refl)|].
    exact (conj (PtwCanonical.selected _ _ H P (or_introl F)) (PtwTranslated.direct _ _ H F)).
  - split;[right;exists q;exact Q|].
    exact (conj (PtwCanonical.selected _ _ H (proj1 Q) (or_intror A)) C).
Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
  intros E (G & D & h & k & t & u & C & N & O).
  apply (PtwLookupRecords.records _ _ _ _ L E). split;[exact G|]. split;[exact D|].
  exists h,k,t,u. split;[exact C|]. split;[exact N|].
  change (if enabled_i (s (S j)) then
       negb (flag (s u) 160122)=flag (s (S j)) 209065 /\
       exists v, PtwItlb.source snaps u v /\ matching_itlb snaps j v /\
        PtwLookupRecords.translated (s u) (PtwAligned.packet (s v) true)
     else WalkBare.bypass (s u)).
  destruct (enabled_i (s (S j)));[|exact O].
  destruct O as (mode & v & M & Y & K & A).
  destruct (PtwRetire.routed _ _ _ _ L h k t u C N) as [J [R _]].
  destruct (Stq.on_trace _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia))) as [d [H U]].
  destruct (route d u v H Y) as [W [V X]].
  destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(destruct N;lia) W) as [B [P _]].
  destruct v as [|v];[lia|].
  pose proof (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) as Lv.
  destruct (PtwLookupAccess.result d (s u) _ _ _ _ _ H U V R M Lv P X) as [F T].
  split;[exact (eq_trans (f_equal negb F) A)|].
  exists (S v). exact (conj W (conj K T)).
Qed.
End Run.
End PtwIwalk.
