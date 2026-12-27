From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
Module PipelineClosure.
Import Bus Frame.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition ordinary:= StqFastTypeQNoA.rv32im s (S j) /\ word old 89879=0 /\ IrqWinner.admits old.
(* Each constructor fixes the result to test, independently of checker outputs. *)
Inductive path:Prop -> Prop :=
| interrupt:CsrIrq.taken old=true -> path (~PipelineTrapTop.irq_mismatch env s j)
| alu:ordinary -> GprPositiveLookup.encoding x -> PipelineDirect.direct old ->
  PipelineDualChecker.cases env s j -> path (~KnownMismatch.seip env s j i)
| alu_walk:ordinary -> GprPositiveLookup.encoding x -> PipelineWalk.fetch env s j i ->
  (PipelineFetchReport.accepts old i=true -> PipelineDualChecker.cases env s j) ->
  path (PipelineFetchReport.accepts old i=true /\ ~KnownMismatch.seip env s j i)
| branch:ordinary -> PipelineBranch.supported x -> PipelineBruBusyChecker.sources s j x ->
  PipelineDirect.direct old ->
  path (word st 215646=0 /\ ~KnownMismatch.seip env s j i)
| branch_walk:ordinary -> PipelineBranch.supported x -> PipelineBruBusyChecker.sources s j x ->
  PipelineWalk.fetch env s j i ->
  path (FetchValid.fault old i=false /\ word st 215646=0 /\ ~KnownMismatch.seip env s j i)
| memory:ordinary -> PipelineDirect.direct old -> StqStaMode.direct old=true ->
  PipelineMemoryChecker.operation env s j ->
  path (FaultData.aligned st /\ ~KnownMismatch.seip env s j i)
| store:ordinary -> StqProtocol.stores (LoadHistory.key x)=true ->
  PipelineWalk.request env s j i x -> ~PipelinePulseEvidence.store_fault env s j ->
  path (PipelineStoreReport.safe env s j /\ ~KnownMismatch.seip env s j i)
| load:ordinary -> LoadHistory.loads (LoadHistory.key x)=true ->
  PipelineWalk.request env s j i x -> ~PipelinePulseEvidence.load_fault env s j ->
  (PipelineLoadChecker.ready env s j -> bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j) ->
  path (PipelineLoadReport.safe env s j /\ ~KnownMismatch.seip env s j i).
Theorem exact_step init P:DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) old i -> path P -> (PhysicalChecker.checked st <-> P).
Proof.
 intros L E R. destruct R as [T|[N [F I]] K D C|[N [F I]] K W C|
  [N [F I]] B D M|[N [F I]] B D W|[N [F I]] M A C|[N [F I]] K W G|[N [F I]] K W G D].
 - split;[exact (PipelineTrapTop.complete _ _ _ _ L T)|intro X].
   exact (CheckerOnly.check _ _ _ _ L (proj2 (PipelineTrapTop.requirements _ _ _ _ L T) X)).
 - exact (PipelineDualChecker.direct _ _ _ _ L E N K (conj F (conj I D)) C).
 - exact (PipelineDualChecker.translated _ _ _ _ L E N K F I W C).
 - exact (PipelineBruBusyFault.direct _ _ _ _ L E N F I B D M).
 - exact (PipelineBruBusyFault.walk _ _ _ _ L E N F I B D W).
 - exact (PipelineMemoryChecker.direct _ _ _ _ L E N F I M A C).
 - pose proof (PipelinePulseEvidence.store _ _ _ _ L E N F I K W (fun _=>G)) as Y.
   split;[intro X|intro X;exact (proj1 (proj2 Y X))].
   pose proof (PipelineStoreChecker.necessary _ _ _ _ L E N F I K X) as U.
   exact (conj (proj1 U) (proj1 (KnownMismatch.seip_iff env s j i) (proj2 U))).
 - exact (PipelinePulseEvidence.load _ _ _ _ L E N F I K W (fun _=>G) D).
Qed.
End Step.
Definition selected (env:nat->State) (s:nat->IFF) j :=
 Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))).
Definition covered env s k:=forall j,S j=k -> selected env s j -> exists P,path env s j P.
Definition accepted env s k:=forall j,S j=k -> selected env s j -> forall P,path env s j P -> P.
Theorem checker init env s k:DutTrace.legal init env s k -> covered env s k ->
 (PhysicalChecker.checked (fst(s k)) <-> accepted env s k).
Proof.
 intros L D. split.
 - intros C j J E P A. subst k. exact (proj1 (exact_step _ _ _ _ _ L E A) C).
 - intro C. destruct k as [|j].
   + apply (Retirement.on_trace _ _ _ _ L). intros n H;discriminate.
   + destruct (Frame.at_edge _ _ _ _ L) as [d H].
     destruct (ReadTrace.active_dec _ _ H) as [B|N];[|exact (PhysicalGuard.disabled _ _ _ _ L N)].
     pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
     destruct (D j eq_refl E) as [P A].
     exact (proj2 (exact_step _ _ _ _ _ L E A) (C j eq_refl E P A)).
Qed.
Definition failures_free env s k:= accepted env s k /\ ~PipelineTrapTop.conflict env s k.
Theorem cycle init env s k:DutTrace.legal init env s k -> covered env s k ->
 (DutTrace.safe (fst(s k)) <-> failures_free env s k /\ PipelineTrapTop.rest env s k).
Proof.
 intros L D. rewrite (Safety.split_ports _ _ _ _ L),(checker _ _ _ _ L D),
 (Refinement.diagnostics _ _ _ _ L),(PipelineTrapTop.residual _ _ _ _ L).
 unfold failures_free. tauto.
Qed.
Theorem prefix init env s k:DutTrace.legal init env s k ->
 (forall r,(r<=k)%nat -> Validation.warm env r 4 -> covered env s r) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
 (forall r,(r<=k)%nat -> Validation.warm env r 4 ->
  failures_free env s r /\ PipelineTrapTop.rest env s r)).
Proof.
 intros L D. split.
 - intros C r T W. exact (proj1 (cycle _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L T)
    (D r T W)) (C r T)).
 - intros C r T. pose proof (WbRobRetained.prefix _ _ _ _ r L T) as R.
   destruct (Validation.window _ _ _ _ 4 R) as [W|[n [U A]]].
   + exact (proj2 (cycle _ _ _ _ R (D r T W)) (C r T W)).
   + exact (ResetFifthSafe.window _ _ _ n _ R A U).
Qed.
Theorem execution start env:exists s,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env s k) /\
 (forall other,DutTrace.legal start env other k -> forall j,(j<=k)%nat -> other j=s j) /\
 (DutEnvironment.admissible start env k ->
   (covered env s k -> (PhysicalChecker.checked (fst(s k)) <-> accepted env s k)) /\
   ((forall r,(r<=k)%nat -> Validation.warm env r 4 -> covered env s r) ->
    ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
     (forall r,(r<=k)%nat -> Validation.warm env r 4 ->
       failures_free env s r /\ PipelineTrapTop.rest env s r)))).
Proof.
 destruct (Validation.execution start env) as [s H]. exists s. intro k.
 destruct (H k) as [A [U _]]. split;[exact A|]. split;[exact U|].
 intro X. exact (conj (checker _ _ _ _ (proj1 A X)) (prefix _ _ _ _ (proj1 A X))).
Qed.
End PipelineClosure.
