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
From Huma Require Import HumaDutPtwNextRefRecords HumaDutPtwNextLineHistory HumaDutModeTrace.
From Huma Require Import HumaDutPtwNextDrobHistory HumaDutPtwNextDport HumaDutPtwNextLineRecords
  HumaDutExLoadMux HumaDutReadZero HumaDutLoadDecode HumaDutPtwNextLanes HumaDutPtwNextAccess.
From Huma Require Import HumaDutPtwNextDCache HumaDutPtwNextDCacheRows HumaDutPtwNextDWrite
 HumaDutPtwNextDLayout HumaDutPtwNextDrecords.
From Huma Require Import HumaDutPtwNextDCached HumaDutPtwNextDFlow HumaDutPtwNextDPaths
 HumaDutPtwNext HumaDutPtwNextDArray.
Module PtwDReady.
Import PtwRetire PtwAccess ReadZero PtwDCached PtwNext.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:Bus.routed d st).
Lemma writing : PhysicalGuard.is_bit d st 2 ->
  PtwDArray.enabled st=true -> PtwValid.ready st PtwValid.data_c=true.
Proof.
  intros [rst R]. pose proof (PtwDPaths.ctrl _ _ H (Tap 284384 122 (Some 61) 807 378)
    ltac:(vm_compute;repeat constructor;discriminate)) as X.
  pose proof (land _ _ H 90018 807 400 (tap_expr 1 (Tap 284384 122 (Some 61) 807 378)) (node 90017) _ _
    ltac:(vm_compute;reflexivity) X (tap_bit _ _ H 90017 302 527 ltac:(vm_compute;auto))) as V.
  pose proof (land _ _ H 155765 807 435 (node 2) (node 90018) _ _
    ltac:(vm_compute;reflexivity) R V) as D.
  unfold PtwDArray.enabled. rewrite (ReadRoute.bit_value _ _ _ _ D), !andb_true_iff.
  intros [_ [T _]]. change (flag st 271556=true). destruct (flag st 271556) eqn:K;[reflexivity|].
  pose proof (proj1 (proj1 (PtwDFlow.no_response _ _ H U K))) as Z0.
  change (PtwDPaths.sense st (284384,61)=true) in T. congruence.
Qed.
End Logic.
Theorem enabled start env snaps j :
  DutTrace.legal start env snaps j ->
  let st:=fst (snaps j) in
  PtwDArray.enabled st=true -> PtwValid.ready st PtwValid.data_c=true.
Proof.
  intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ L) as [a0 [J [K Q]]].
  apply (writing a0 st J).
  - intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h u b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X).
  - destruct (Q _ _ _ Retire.reset_row) as [v [X V]].
    change (0 <= v < 2) in X. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd a0 st 2 = sfind 2 (env j)) in Z0. rewrite V in Z0.
    assert (v=0 \/ v=1) as [-> | ->] by lia; [exists false|exists true];exact Z0.
Qed.
Lemma from_port start env snaps c k t :
 DutTrace.legal start env snaps k -> In c PtwDport.channels -> route snaps c k t ->
 flag (fst (snaps (S t))) 271556=true.
Proof.
 intros L C. unfold route. destruct (flag (fst (snaps k)) (id (PtwDport.bypass c))) eqn:E.
 - intros <-. destruct (flag (fst (snaps k)) 271556) eqn:K;[reflexivity|].
   destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
   pose proof (proj1 (Forall_forall _ _) (proj2 (PtwDFlow.no_response _ _ H U K)) _ C) as X.
   congruence.
 - intros [q [_ [N [W _]]]]. unfold PtwDWrite.write in W. apply andb_true_iff in W as [W _].
   exact (enabled _ _ _ _ (PtwPair.earlier _ _ _ _ L (S t) ltac:(lia)) W).
Qed.
Section Run.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Let s:=fun n=>fst (snaps n).
Let i:=Slots.slot (env (S j)).
Definition source :=
 request (s (S j)) false=true ->
 exists c k t, In c (PtwDrecords.channels (LoadDecode.store (s (S j)))) /\
 PtwDrobHistory.origin snaps j i k (id (PtwDport.result c)) /\
 flag (s k) (id (PtwDport.enabled c))=true /\ route snaps c k t /\
 PtwDrecords.tags (s j) (word (s (S j)) 212615) (s (S t)).
Definition contract :=
  WalkFtq.guards (s j) i /\ source /\
  exists h k t u, PtwRetire.chain env snaps j h k t /\ PtwRetire.latest snaps t u /\
    (if PtwLineRecords.enabled (s j) then
       exists m v, word (s u) 235493=PA.mode_code m /\ PtwLineRecords.source env snaps u v /\ PtwLineRecords.tags (s j) i (s v) /\
          word (s j) 235493=PA.mode_code m /\ PtwRefRecords.representable (s v) m
     else WalkBare.bypass (s u)).
Hypothesis L:DutTrace.legal start env snaps (S j).
Lemma sufficient : source -> PtwDCached.source env snaps j.
Proof.
 intros D R. destruct (D R) as (c & k & t & I & O & A & B & T).
 exists c,k,t. split;[exact I|]. split;[exact O|]. split;[exact A|]. split;[exact B|].
 destruct O as [_ [N _]]. split;[|exact T].
 exact (from_port _ _ _ _ _ _ (PtwPair.earlier _ _ _ _ L k ltac:(lia)) (PtwDrecords.channel _ _ I) B).
Qed.
Lemma path : source -> PtwRecords.path snaps j i false.
Proof. intro D. exact (PtwDCached.path _ _ _ _ L (sufficient D)). Qed.
Theorem records : Priority.event (env j) (env (S j)) (s j) i -> contract ->
 WalkMode.records (s j) (s (S j)) i.
Proof.
 intros E [G [D F]]. exact (PtwLineRecords.records _ _ _ _ L E (conj G (conj (path D) F))).
Qed.
End Run.
End PtwDReady.
