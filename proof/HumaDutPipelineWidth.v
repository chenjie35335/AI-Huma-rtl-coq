From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq HumaDutStqTrace.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaStore.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaWitness.
From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqStaHistory.

From Huma Require Import HumaDutStqFastTypeQBSingleFinal HumaDutStoreSingle HumaDutStqFastSingle
 HumaDutStqFastOutputs HumaDutStqFastCode HumaDutFetchLine HumaDutLoadFetch HumaDutCsrEvent
 HumaDutUpstream HumaDutSequential HumaDutMatchSource HumaDutMemStep HumaDutChecker HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBSingleChecker HumaDutStqFastTypeQNoA
 HumaDutFrontRetired HumaDutSharedIssue HumaDutMatchRobPath HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQBDChecker HumaDutStqFastTypeQBDFinal HumaDutStqProtocol.
From Huma Require Import HumaDutGprOriginCommit HumaDutGprSplit.
From Huma Require Import HumaDutStqFastTypeQBFChecker HumaDutStqFastTypeQBFReplay.
Module PipelineWidth.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let event:=Priority.event (env j) (env (S j)) old i.
Lemma instruction : event ->
 PhysicalChecker.matching old st i /\ x=Sequential.fetch env s j i.
Proof.
 intro E. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 split.
 - exact (proj2 (MatchRobPath.reduction _ _ _ _ L E) (proj1 (FrontRetired.reduce _ _ _ _ i P R))).
 - pose proof (proj1 (FrontRetired.exact_word _ _ _ _ i P R)) as W.
   rewrite (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror H))) in W. exact W.
Qed.
Theorem sources n : (62<=n<=66)%nat -> PhysicalEvent.passes st n.
Proof.
 intro R. refine (GprSplit.on_trace _ _ _ _ n L ltac:(lia) _).
 intros E T. rewrite (proj2 (Nat.leb_le n 66) ltac:(lia)).
 intros _ _ A. exact (proj1 (instruction E) (or_intror A)).
Qed.
Theorem checker22 :
 (event -> CsrIrq.arbitration old st) -> PhysicalEvent.passes st 22.
Proof.
 intro K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (StqFastTypeQBSingleChecker.checker22 _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ P N) (FrontRetired.pending _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N))).
 intro E. exact (conj (K E) (proj1 (instruction E))).
Qed.
Theorem checker23 :
 (event -> CsrIrq.arbitration old st /\
    (StqProtocol.fires st i=true -> StqFastTypeQBFReplay.data env s j i x)) ->
 PhysicalEvent.passes st 23.
Proof.
 intro K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 apply (StqFastTypeQBFChecker.checker23 _ _ _ _ L (StqFastTypeQNoA.plain _ _ _ _ P N) (FrontRetired.pending _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N))).
 intro E. destruct (K E) as [C D]. destruct (instruction E) as [M W].
 rewrite W in D. exact (conj C (conj M D)).
Qed.
Theorem zero23 :
 (event -> CsrIrq.arbitration old st /\ (StqProtocol.fires st i=true -> bitSlice x 20 25=0)) ->
 PhysicalEvent.passes st 23.
Proof.
 intro K. apply checker23. intros E. destruct (K E) as [C Z0].
 split;[exact C|]. intro Y. exact (StqFastTypeQBFReplay.zero _ _ _ _ _ (Z0 Y)).
Qed.
End Trace.
End PipelineWidth.
