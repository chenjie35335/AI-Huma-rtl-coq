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
From Huma Require Import HumaDutPtwNextIwalk HumaDutPtwNextRefResult HumaDutPtwNextPhysical.
Module PtwRefRecords.
Import PtwRetire PtwAccess PtwIwalk.
Definition representable src mode :=
  let z:=PtwAligned.packet src true in
  let r:=bitSlice z 65 97 in let l:=bitSlice z 0 32 in
  PtwRefResult.valid r l mode=true -> PtwRefResult.supported r l=true.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition contract :=
  WalkFtq.guards (s j) i /\ PtwRecords.path snaps j i false /\
  exists h k t u, chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if enabled_i (s (S j)) then
       exists mode v, effective (s u) true=PA.mode_code mode /\ source snaps u v /\ matching_itlb snaps j v /\
          word (s (S j)) 232776=PA.mode_code mode /\ representable (s v) mode
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma captured h k t u : chain env snaps j h k t -> PtwRetire.latest snaps t u ->
  word (s (S j)) 104445=bitSlice (word (s u) 329497) 65 97 /\
  word (s (S j)) 104515=bitSlice (word (s u) 329497) 0 32.
Proof.
  intros (F & R & Q & N) (V & I & Tail).
  pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
  pose proof (WalkIqPte.delivered _ _ _ _ _ _ _ _ Prev B F R Q) as P.
  destruct (MatchFront.selected _ _ _ _ _ _ _ Prev F R) as [[K M] Z].
  pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
  destruct (WalkIqOrigin.decode _ _ _ _ _ Lk Q) as [T Y].
  destruct (WalkIqLookup.from_iq _ _ _ _ _ Lk N Q) as (v & W & J & X & Rest & A).
  assert (v=u).
  { destruct (Nat.lt_trichotomy v u) as [U|[U|U]];[|exact U|].
    - pose proof (Rest u ltac:(lia)) as D. change (flag (s u) 158920=false) in D. change (flag (s u) 158920=true) in I. congruence.
    - pose proof (Tail v ltac:(lia)) as D. change (flag (s v) 158920=true) in J. change (flag (s v) 158920=false) in D. congruence. }
  subst v. destruct A as (_ & _ & _ & _ & E & D).
  pose proof (PtwInputs.selected _ _ _ _ true L) as X1.
  pose proof (PtwPhysical.selected _ _ _ _ L) as X0.
  change (word (s (S j)) 104445=bitSlice (fetch (s j) i) 32 64) in X1.
  change (word (s (S j)) 104515=bitSlice (fetch (s j) i) 0 32) in X0.
  rewrite X1,X0.
  rewrite <- (PtwRecords.sub _ 32 64 ltac:(lia) ltac:(lia)), <- (PtwRecords.sub _ 0 32 ltac:(lia) ltac:(lia)).
  change (StqWrite.cut (fetch (s j) i) 0 130=word (s t) 177166) in P.
  rewrite P. exact (conj E D).
Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
  WalkMode.records (s j) (s (S j)) i.
Proof.
  intros E (G & D & h & k & t & u & C & N & O).
  apply (PtwIwalk.records _ _ _ _ L E). split;[exact G|]. split;[exact D|].
  exists h,k,t,u. split;[exact C|]. split;[exact N|].
  change (if enabled_i (s (S j)) then
       exists mode v, effective (s u) true=PA.mode_code mode /\ source snaps u v /\ matching_itlb snaps j v /\
          negb (expected (s v) true PA.Fetch mode)=flag (s (S j)) 209065
     else WalkBare.bypass (s u)).
  destruct (enabled_i (s (S j)));[|exact O].
  destruct O as (mode & v & M & Y & K & A & Supp).
  exists mode,v. split;[exact M|]. split;[exact Y|]. split;[exact K|].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (captured _ _ _ _ C N) as [X1 X0].
  rewrite (PtwRefResult.decision d (s (S j)) mode H A),X1,X0.
  destruct (PtwRetire.routed _ _ _ _ L h k t u C N) as [J _].
  destruct (Frame.at_edge _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia))) as [d' H'].
  pose proof (proj1 (PtwIwalk.route snaps d' u v H' Y)) as W.
  destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(destruct N;lia) W) as [B [P Z]].
  change (word (s u) 329497=PtwAligned.packet (s v) true) in Z. rewrite Z.
  destruct v as [|v];[lia|].
  pose proof (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) as Lv.
  rewrite (PtwRefResult.check_result (s (S v)) mode (PtwAligned.aligned _ _ _ _ true Lv P)).
  destruct (PtwRefResult.valid _ _ _) eqn:Ok;[rewrite (Supp Ok)|];reflexivity.
Qed.
End Run.
End PtwRefRecords.
