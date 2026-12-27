From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutChecker HumaDutReadTrace HumaDutReadRoute HumaDutFrame HumaDutPriority
 HumaDutRetire HumaDutRetirement HumaDutRefinement HumaDutTrapOrigin HumaDutTrapAgreement
 HumaDutIrqCoverage HumaDutTrapNextEpc HumaDutSlots HumaDutEdgeRetire HumaDutEdge
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutResetWindow HumaDutResetOffers
 HumaDutResetFifth HumaDutResetSafety HumaDutValidation HumaDutEnvironment HumaDutExistence.
From Huma Require Import HumaDutArithmeticRoute HumaDutStoreDecoded HumaDutArithmeticProducer HumaDutArithmetic HumaDutCsrNormalMasks HumaDutCsrRoute.
From Huma Require Import HumaDutOrdinaryEntry HumaDutMatchSource HumaDutMatchFront
 HumaDutGprPositiveLookup HumaDutMatchRobPath HumaDutGprOriginCommit HumaDutSequential.
From Huma Require Import HumaDutFaultStore HumaDutFaultPage HumaDutFetchValid HumaDutIrqWinner HumaDutBus.
From Huma Require Import HumaDutCsrPathExact HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutCsrIrq.
From Huma Require Import HumaDutFrontOrigin HumaDutFrontSweep HumaDutSharedIssue.
From Huma Require Import HumaDutFrontTranslation.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutLoadHistory HumaDutStqProtocol HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineStore HumaDutPipelineWidth HumaDutPipelineArithmetic.
From Huma Require Import HumaDutPipelineControl HumaDutPipelineFlow.
From Huma Require Import HumaDutCheckerOnly HumaDutVector HumaDutEpcStep HumaDutIrqSources
 HumaDutRobDoneSpan HumaDutSeip HumaDutCsrPathTerminal HumaDutTrapNextReplay.
Module PipelineSeipTop.
From Huma Require Import HumaDutLoadCore HumaDutWbRobEdge HumaDutWbRobRetained.
Import Bus LoadLogic.
Definition changed pins old := flag pins 6=true /\ flag pins 5<>Z.testbit (word old 235487) 9.
Lemma stable pins old : ~changed pins old <-> Seip.stable pins old.
Proof.
 split.
 - intros H G. destruct (Bool.bool_dec (flag pins 5) (Z.testbit (word old 235487) 9)) as [A|A].
   + exact A.
   + exfalso. exact (H (conj G A)).
 - intros H [G B]. exact (B (H G)).
Qed.
Definition direct old :=
 CsrIrq.taken old=true /\ IrqSources.domain old=true /\
 (Vector.direct old \/ Vector.tv old mod 4=1) /\ EpcStep.even old.
Definition irq_history (env:nat->State) (snapshots:nat->IFF) j :=
  let old := fst (snapshots j) in let m := TrapNextIrq.replay snapshots j in
  CsrIrq.taken old = true /\
  (TrapNextAdmits.discipline snapshots j \/ TrapNextAdmits.routes old (fst m) (snd m)) /\
  (TrapNextAdmits.distinct (fst m) \/ TrapNextAdmits.no_tie old) /\
  TrapNextVector.configured snapshots j /\ TrapNextEpc.aligned (fst (snapshots (S j))).
Definition ordinary env s j i :=
 Bus.word (fst (s j)) 89879=0 /\ IrqWinner.admits (fst (s j)) /\
 (((FaultStore.safe (fst (s j)) (fst (s (S j))) i /\ (StoreDecoded.packet env s j i \/ StoreDecoded.issued env s j i)) \/
   (FetchValid.fault (fst (s j)) i=false /\ (GprPositiveLookup.encoding (Sequential.fetch env s j i) /\ FrontRetired.matching env s j i) /\
    ((ArithmeticRoute.delivery env s j i /\
       (bitSlice (Sequential.fetch env s j i) 7 12=0 -> SharedIssue.origin env s j i)) \/
     (Arithmetic.value_ok env s j i /\ SharedIssue.origin env s j i)))) /\
  FrontTranslation.contract env s j).
(* One physical instruction and one issue history feed the checker and both
   functional paths. The memory obligations do not repeat the FTQ proof. *)
Definition pipeline env s j i :=
 let old:=fst (s j) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 Bus.word old 89879=0 /\ IrqWinner.admits old /\
 StqFastTypeQNoA.rv32im s j /\
 FrontTranslation.memory env s j /\
 ((StqProtocol.stores (LoadHistory.key x)=true /\ FaultStore.safe old (fst (s (S j))) i /\
   PipelineStore.inputs env s j i x) \/
  (GprPositiveLookup.encoding x /\ FetchValid.fault old i=false /\
   (ArithmeticRoute.delivery env s j i \/ PipelineArithmetic.supply env s j i \/ Arithmetic.value_ok env s j i \/ PipelineArithmetic.final_data s j i x))).
Definition control env s j i :=
 PipelineControl.route env s j i /\ PipelineControl.link env s j i /\ FrontTranslation.memory env s j.
Definition flow env s j i := PipelineFlow.route env s j i /\ FrontTranslation.memory env s j.
Definition requirements (env:nat->State) (s:nat->IFF) k :=
 forall j, S j=k -> Validation.warm env k 5 ->
 let old:=fst(s j) in let i:=Slots.slot (env k) in
 Priority.event (env j) (env k) old i ->
 RobProgress.transition old (fst (s k)) i ->
 ((direct old \/ irq_history env s j) /\ ~changed (env j) old) \/
 ((ordinary env s j i \/ pipeline env s j i \/ control env s j i \/ flow env s j i) /\
  ~(RobSpan.count old=S i /\ changed (env j) old)) \/
 (Refinement.contract env s j i /\ TrapOrigin.clear s j).
Theorem reduce start env s k : DutTrace.legal start env s k ->
 requirements env s k -> CheckerOnly.requirements env s k.
Proof.
 intros L R j U W old i E P. specialize (R j U W E P). subst k.
 pose proof (CsrPathTerminal.previous_iff _ _ _ _ L E) as V. fold old in V.
 destruct R as [[[D|H] Z]|[[A Z]|R]].
 - left. destruct D as (T&D&Q&B). exact (conj T (conj D (conj Q (conj B (proj1 (stable _ _) Z))))).
 - right;left. destruct H as (T&D&N&Q&B).
   exact (conj T (conj D (conj N (conj Q (conj B (proj1 V (proj1 (stable _ _) Z))))))).
 - assert (M:CsrPathExact.required env s j i).
   { intro J. apply (proj1 V), (proj1 (stable _ _)). intro X. exact (Z (conj J X)). }
   right;right. destruct A as [(F&B&O&T)|[(F&B&N&T&O)|[(D&H&X)|[D H]]]].
   + left;left. exact (conj F (conj B (conj O (conj T M)))).
   + left;right. exact (conj F (conj B (conj N (conj T (conj M O))))).
   + right;left. exact (conj D (conj H (conj X M))).
   + right;right;left. exact (conj D (conj H M)).
 - right;right;right;right;right. exact R.
Qed.
Theorem check start env s k : DutTrace.legal start env s k ->
 requirements env s k -> PhysicalChecker.checked (fst (s k)).
Proof. intros L R. exact (CheckerOnly.check _ _ _ _ L (reduce _ _ _ _ L R)). Qed.
Definition aligned env snapshots k :=
  forall j, S j = k ->
    let old := fst (snapshots j) in let i := Slots.slot (env k) in
    Priority.event (env j) (env k) old i ->
    RobProgress.transition old (fst (snapshots k)) i ->
    (forall n, (n<=i)%nat -> let r := RobPhysical.index old n in
      WbRobEdge.replaced old r = false /\
      (CsrIrq.taken old = false -> WbRobEdge.ready old r /\ WbRobEdge.ready (fst (snapshots k)) r)) ->
    ((direct old \/ irq_history env snapshots j) /\ ~changed (env j) old) \/ Refinement.contract env snapshots j i.
Definition prepared env snapshots k :=
 (forall j, S j = k -> MatchSource.diagnostics env snapshots j) -> aligned env snapshots k.
Theorem prepare start env s k : DutTrace.legal start env s k ->
 prepared env s k -> Refinement.prepared env s k.
Proof.
 intros L R D j U old i E P B. specialize (R D j U E P B).
 destruct R as [[[H|H] Z]|X];[| |right;right;exact X].
 - left. destruct H as (T&H&Q&A). exact (conj T (conj H (conj Q (conj A (proj1 (stable _ _) Z))))).
 - right;left. destruct H as (T&H&N&Q&A).
   exact (conj T (conj H (conj N (conj Q (conj A (proj1 (stable _ _) Z)))))).
Qed.
Theorem exact_requirements start env s k : DutTrace.legal start env s k ->
 CheckerOnly.requirements env s k <-> requirements env s k.
Proof.
 intro L. split;[|exact (reduce _ _ _ _ L)].
 intros R j U W old i E P. specialize (R j U W E P). subst k.
 pose proof (CsrPathTerminal.previous_iff _ _ _ _ L E) as V. fold old in V.
 assert (G:CsrPathExact.required env s j i -> ~(RobSpan.count old=S i /\ changed (env j) old)).
 { intros D [B X]. exact (proj2 (stable _ _) (proj2 V (D B)) X). }
 destruct R as [(T&D&Q&A&Z)|[(T&D&N&Q&A&Z)|[[R|R]|[(D&H&X&M)|[(D&H&M)|R]]]]].
 - left. split;[left;exact (conj T (conj D (conj Q A)))|exact (proj2 (stable _ _) Z)].
 - left. split;[right;exact (conj T (conj D (conj N (conj Q A))))|exact (proj2 (stable _ _) (proj2 V Z))].
 - destruct R as (F&B&O&T&M). right;left;split;[left;exact (conj F (conj B (conj O T)))|exact (G M)].
 - destruct R as (F&B&N&T&M&O). right;left;split;[right;left;exact (conj F (conj B (conj N (conj T O))))|exact (G M)].
 - right;left;split;[right;right;left;exact (conj D (conj H X))|exact (G M)].
 - right;left;split;[right;right;right;exact (conj D H)|exact (G M)].
 - right;right;exact R.
Qed.
Theorem prefix start env s k : DutTrace.legal start env s k ->
 (forall j, (j<=k)%nat -> prepared env s j) ->
 ((forall j, (j<=k)%nat -> DutTrace.safe (fst (s j))) <->
  (forall j, (j<=k)%nat -> Refinement.residual env s j)).
Proof.
 intros L Q. apply (Refinement.prefix _ _ _ _ L).
 intros j J. exact (prepare _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L J) (Q j J)).
Qed.
End PipelineSeipTop.
