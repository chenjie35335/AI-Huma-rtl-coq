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
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
Module PipelineRetirement.
Import Bus Frame PipelineClosure.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition opcode:=
 GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 (StqStaMode.direct old=true /\ (StqProtocol.stores (LoadHistory.key x)=true \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ (FaultData.aligned st -> PipelineMemoryChecker.supplied env s j)))).
Definition supported:=CsrIrq.taken old=false -> ordinary s j /\ PipelineDirect.direct old /\ opcode.
Definition seip:=RobSpan.count old=S i /\ flag (env j) 6=true /\
 flag (env j) 5<>Z.testbit (word old 235487) 9.
Definition mismatch:=
 if CsrIrq.taken old then PipelineTrapTop.irq_gap (env j) old
 else seip \/ (PipelineBranch.supported x /\ word st 215646<>0) \/
 ((StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true) /\
  ~FaultData.aligned st).
(* An LDQ collision cannot invalidate an instruction that has no
   relevant register input. Test only fields used by this opcode. *)
Definition independent:=
 let z:=bitSlice x 15 20 =? 0 in let both:=z && (bitSlice x 20 25 =? 0) in
 let op:=x mod 128 in
 if op =? 51 then (bitSlice x 7 12 =? 0) || both else
 if op =? 19 then (bitSlice x 7 12 =? 0) || z else
 if op =? 99 then bitSlice x 15 20 =? bitSlice x 20 25 else
 if op =? 35 then both else if (op =? 103) || (op =? 3) then z else true.
Definition available:=PipelineStoreWindow.quiet s j \/ independent=true.
Lemma arithmetic_source:available -> PipelineDualChecker.cases env s j.
Proof.
 intros [Q|B];[left;now left|]. right. unfold PipelineDirect.free. fold i x.
 unfold independent in B;cbv zeta in B.
 destruct (Z.eq_dec (bitSlice x 7 12) 0) as [R|R];[now left|right].
 rewrite (proj2 (Z.eqb_neq _ _) R) in B. split;intro O;rewrite O in B.
 - change ((bitSlice x 15 20 =? 0)=true) in B. left;now apply Z.eqb_eq.
 - change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in B.
   now rewrite andb_true_iff,!Z.eqb_eq in B.
Qed.
Lemma branch_source:available -> PipelineBranch.supported x -> PipelineBruBusyChecker.sources s j x.
Proof.
 intros [Q|B] [V _];[right;right;now right|].
 unfold independent in B;cbv zeta in B.
 destruct V as [O|[O|O]];[rewrite O in B|rewrite O in B|now left].
 - right;left. split;[exact O|]. now apply Z.eqb_eq.
 - right;right;left. split;[now apply Z.eqb_eq|lia].
Qed.
Lemma memory_source:available ->
 (StqProtocol.stores (LoadHistory.key x)=true \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ (FaultData.aligned st -> PipelineMemoryChecker.supplied env s j))) ->
 PipelineMemoryChecker.operation env s j.
Proof.
 intros Q [K|[K Z]].
 - right. split;[exact K|]. destruct Q as [Q|B];[now left|right].
   unfold independent in B;cbv zeta in B. rewrite (StqFastTypeStore.store_opcode _ K) in B.
   change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in B.
   now rewrite andb_true_iff,!Z.eqb_eq in B.
 - left. split;[exact K|]. split;[|exact Z]. destruct Q as [Q|B];[now left|right].
   unfold independent in B;cbv zeta in B. rewrite (StqFastTypeStore.load_opcode _ K) in B.
   now apply Z.eqb_eq.
Qed.
Variable init:State.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:selected env s j.
Lemma pin: KnownMismatch.seip env s j i <-> seip.
Proof.
 unfold KnownMismatch.seip,seip,old. destruct j as [|t].
 - destruct (CheckerOnly.age _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E));lia.
 - rewrite (CsrPathCommand.history _ _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Lemma regular: supported -> available ->
 ~mismatch -> PhysicalChecker.checked st.
Proof.
 intros H Q G. unfold mismatch in G.
 destruct (CsrIrq.taken old) eqn:T.
 - apply (proj2 (exact_step _ _ _ _ _ L E (interrupt env s j T))). intros [_ M]. exact (G M).
 - destruct (H T) as [A [D [K|[B|[M R]]]]].
   + apply (proj2 (exact_step _ _ _ _ _ L E (alu env s j A K D (arithmetic_source Q)))).
     fold i st. rewrite pin. tauto.
   + apply (proj2 (exact_step _ _ _ _ _ L E (branch env s j A B
      (branch_source Q B) D))). fold i st. rewrite pin.
     split;[destruct (Z.eq_dec (word st 215646) 0);tauto|tauto].
   + assert (Y:StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true)
       by tauto.
     assert (U:PipelineMemoryChecker.operation env s j)
     by exact (memory_source Q R).
     apply (proj2 (exact_step _ _ _ _ _ L E (memory env s j A D M U))). fold i st. rewrite pin.
     split;[|tauto]. unfold FaultData.aligned;cbv zeta. split;intro W;
      match goal with |- ?z=0 => destruct (Z.eq_dec z 0) as [Z|Z];[exact Z|exfalso;apply G;
       right;right;split;[exact Y|unfold FaultData.aligned;cbv zeta;tauto]] end.
Qed.
Lemma necessary: supported -> available ->
 PhysicalChecker.checked st -> ~mismatch.
Proof.
 intros H Q C. unfold mismatch. destruct (CsrIrq.taken old) eqn:T.
 - intro G. exact (PipelineTrapTop.complete _ _ _ _ L T C (conj E G)).
 - destruct (H T) as [A [D O]]. pose proof A as [N [F I]].
   assert (R:StqFastTypeQNoA.rv32im s j) by (intros a b X;apply N;lia).
   intros [G|[[B M]|[[K|K] M]]].
   + apply (proj2 pin) in G. revert G.
     destruct O as [K|[B|[P X]]].
     * exact (proj1 (PipelineDualChecker.direct _ _ _ _ L E N K (conj F (conj I D))
         (arithmetic_source Q)) C).
     * exact (proj2 (proj1 (PipelineBruBusyFault.direct _ _ _ _ L E N F I B
         (branch_source Q B) D) C)).
     * assert (U:PipelineMemoryChecker.operation env s j)
       by exact (memory_source Q X).
       exact (proj2 (proj1 (PipelineMemoryChecker.direct _ _ _ _ L E N F I D P U) C)).
   + exact (M (proj2 (PipelineBruBusyFault.necessary _ _ _ _ L E N F I B C))).
   + exact (M (proj1 (proj2 (proj1 (PipelineStoreChecker.necessary _ _ _ _ L E N F I K C))))).
   + exact (M (proj1 (proj2 (proj1 (PipelineLoadChecker.necessary _ _ _ _ L E R F I K C))))).
Qed.
Definition mixed:=exists r q,(S(S r)+3<=j)%nat /\ 0<=q<64 /\ PipelineLoadHazard.incident env s r q.
Definition unresolved:=exists r q,(S(S r)+3<=j)%nat /\ 0<=q<64 /\
 PipelineEpochScan.bad s r q=true /\ PipelineLoadHazard.wraps env s r q /\
 PipelineEpochScan.scan s q r=true /\ PipelineEpochService.delay s r.
Theorem classify:supported ->
 (PhysicalChecker.checked st <-> ~mismatch) \/ (CsrIrq.taken old=false /\ (mixed \/ unresolved)).
Proof.
 intro H. destruct (CsrIrq.taken old) eqn:T.
 - left. unfold mismatch. rewrite T. split.
   + intros C G. exact (PipelineTrapTop.complete _ _ _ _ L T C (conj E G)).
   + intro G. apply (proj2 (exact_step _ _ _ _ _ L E (interrupt env s j T))).
     intros [_ Z]. exact (G Z).
 - destruct (H T) as [[N _] _].
   pose proof (WbRobRetained.prefix _ _ _ _ (j-2)%nat L ltac:(lia)) as P.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ P ltac:(intros a b X;apply N;lia)) as R.
   destruct (PipelineEpochScan.alarm s (j-2)) eqn:B.
   + right. split;[reflexivity|].
     destruct (PipelineEpochScan.locate _ _ _ _ P R B) as (r&q&U&V&Z&[M|W]).
     * left. exists r,q. split;[lia|auto].
     * right. exists r,q. split;[lia|auto].
   + left. assert (Q:PipelineStoreWindow.quiet s j).
     { right. intros p n U. exact (PipelineLoadHazard.safe _ _ _ _ p n P R
         (PipelineEpochScan.clear _ _ _ B) ltac:(lia)). }
     exact (conj (necessary H (or_introl Q)) (regular H (or_introl Q))).
Qed.
End Step.
(* Only concrete, selected events can invoke an exclusion. Equal-tag wraps
   are returned to the caller as open cases, never excluded here. *)
Definition program env s k:=forall j,S j=k -> selected env s j -> supported env s j.
Definition exception_free env s k:=forall j,S j=k -> selected env s j -> ~mismatch env s j.
Definition prior env s k (P:(nat->State)->(nat->IFF)->nat->Prop):=
 exists j,S j=k /\ selected env s j /\ CsrIrq.taken (fst(s j))=false /\ independent env s j=false /\ P env s j.
Theorem step init env s k:DutTrace.legal init env s k -> program env s k ->
 (PhysicalChecker.checked (fst(s k)) <-> exception_free env s k) \/
 prior env s k mixed \/ prior env s k unresolved.
Proof.
 intros L H. destruct k as [|j].
 - left. split;[intros _ j J;discriminate|intro].
   apply (Retirement.on_trace _ _ _ _ L). intros n A;discriminate.
 - destruct (Frame.at_edge _ _ _ _ L) as [d A].
   destruct (ReadTrace.active_dec _ _ A) as [B|B].
   + pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
     destruct (independent env s j) eqn:I.
     { left. split.
       - intros C t J. injection J as ->. intro. exact (necessary _ _ _ _ L E (H _ eq_refl E) (or_intror I) C).
       - intro G. exact (regular _ _ _ _ L E (H _ eq_refl E) (or_intror I) (G _ eq_refl E)). }
     destruct (classify env s j init L E (H j eq_refl E)) as [C|[T [M|W]]].
     * left. rewrite C. split;[intros G r R;injection R as ->;auto|intro G;exact (G j eq_refl E)].
     * right;left. exists j. exact (conj eq_refl (conj E (conj T (conj I M)))).
     * right;right. exists j. exact (conj eq_refl (conj E (conj T (conj I W)))).
   + left. split.
     * intros _ r R. injection R as ->. intro E. exfalso.
       exact (B (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)).
     * intro. exact (PhysicalGuard.disabled _ _ _ _ L B).
Qed.
Theorem bounded init env s k:DutTrace.legal init env s k -> program env s k ->
 (k<=55)%nat -> ~prior env s k mixed ->
 (PhysicalChecker.checked (fst(s k)) <-> exception_free env s k).
Proof.
 intros L P T M. destruct (step _ _ _ _ L P) as [C|[G|(j&J&_&_&_&r&q&R&_&_&(_&_&_&_&B&_)&_)]].
 - exact C.
 - contradiction.
 - lia.
Qed.
Theorem early init env s k:DutTrace.legal init env s k -> program env s k ->
 (k<=20)%nat -> (PhysicalChecker.checked (fst(s k)) <-> exception_free env s k).
Proof.
 intros L P T. apply (bounded _ _ _ _ L P ltac:(lia)).
 intros (j&J&_&_&_&r&q&R&Q&(_&_&_&U&_)).
 exact (PipelineStoreResidency.excludes s j (S r) q
   (PipelineStoreResidency.no_kill s j ltac:(intros;lia)) ltac:(lia) Q U).
Qed.
Definition diagnostics env s k:=PipelineTrapTop.rest env s k /\ ~PipelineTrapTop.conflict env s k.
Theorem prefix init env s k:DutTrace.legal init env s k -> (k<=55)%nat ->
 (forall r,(r<=k)%nat -> Validation.warm env r 4 -> program env s r /\ ~prior env s r mixed) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> Validation.warm env r 4 -> exception_free env s r /\ diagnostics env s r)).
Proof.
 intros L T D.
 assert (A:forall r,(r<=k)%nat -> Validation.warm env r 4 ->
     (DutTrace.safe (fst(s r)) <-> exception_free env s r /\ diagnostics env s r)).
 { intros r R W. destruct (D r R W) as [P M].
   pose proof (WbRobRetained.prefix _ _ _ _ r L R) as X.
   rewrite (Safety.split_ports _ _ _ _ X),(bounded _ _ _ _ X P ltac:(lia) M),
    (Refinement.diagnostics _ _ _ _ X),(PipelineTrapTop.residual _ _ _ _ X). reflexivity. }
 split;[intros C r R W;exact (proj1 (A r R W) (C r R))|].
 intros C r R. pose proof (WbRobRetained.prefix _ _ _ _ r L R) as X.
 destruct (Validation.window _ _ _ _ 4 X) as [W|[n [B V]]].
 - exact (proj2 (A r R W) (C r R W)).
 - exact (ResetFifthSafe.window _ _ _ n _ X V B).
Qed.
End PipelineRetirement.
