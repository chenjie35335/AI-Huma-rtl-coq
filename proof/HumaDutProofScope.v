From Huma Require Import HumaDutPipelineIntegerWbCross.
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
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineClosure
 HumaDutPipelineTrapTop HumaDutWbRobRetained HumaDutSafety HumaDutResetFifthSafe.
From Huma Require Import HumaDutPipelineConsumer HumaDutPipelineStable HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineFtqFault HumaDutMatchDiag HumaDutPipelineDiagnostics HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineWalkStep HumaDutPipelineTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutMemReady.
From Huma Require Import HumaDutPipelineIrqAdmits HumaDutPipelineDirect HumaDutPipelineWalk
 HumaDutBus HumaDutSlots HumaDutGprOriginMatch HumaDutGprOrigin HumaDutIrqWinner
 HumaDutReadTrace HumaDutFrame HumaDutEdgeRetire HumaDutPipelineLoadEqual
 HumaDutPipelineLoadHazard HumaDutPipelineEpochService HumaDutPipelinePulseCheck HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelineLoadBoundary.
From Huma Require Import HumaDutPipelineTrapCheck HumaDutFenceNextFetch HumaDutTrapEffects.
From Huma Require Import HumaDutPipelineFenceRetire.
From Huma Require Import HumaDutPipelineTrapDecision HumaDutPipelineTrapDecoder
 HumaDutPipelineWidth HumaDutSequential HumaDutCsrRead HumaDutLoadDecode HumaDutLoadHistory
 HumaDutTrapLogic HumaDutEdge HumaDutFenceNextDenied HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineLoadPortFree HumaDutPipelineZicsrIdle HumaDutPipelineZicsrEndpoints HumaDutPipelineZicsrPlain HumaDutPipelineZicsrBefore HumaDutPipelineZicsrReadState HumaDutPipelineZicsrRetire HumaDutPipelineTrapSimple HumaDutTrapCases.
From Huma Require Import HumaDutPipelineFenceExact HumaDutPipelineTrapWalk
 HumaDutPipelineWalkContract HumaDutWalkNextMode HumaDutStoreRetirement.
From Huma Require Import HumaDutIrqExact HumaDutPipelineTrapEvent HumaDutLoadCore.
From Huma Require Import HumaDutPipelineOrdinaryExact.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutStqProtocol HumaDutPipelineStoreReport.
From Huma Require Import HumaDutPipelineRegular HumaDutLdEnable.
From Huma Require Import HumaDutPipelineSfence HumaDutPipelineWait HumaDutPipelineReturn.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus HumaDutPipelineZicsrPermit HumaDutPipelineSystemGates.
From Huma Require Import HumaDutPipelineDomain HumaDutPipelineSystemExclude.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineReturnPermit
 HumaDutPipelineWfiPermit HumaDutPipelineSfencePermit HumaDutPipelineReturnNext
 HumaDutPipelineReturnBits HumaDutPipelineZicsrFetch HumaDutPipelineZicsrReturn
 HumaDutCsrPathExact HumaDutSeip.
From Huma Require Import HumaDutPipelineIllegalTrace HumaDutPipelineIllegalEdge.
From Huma Require Import HumaDutPipelineWalkReport HumaDutPipelineZicsrWalk
 HumaDutPipelineLoadExact HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelineEcallExclude.
From Huma Require Import HumaDutPipelineTrapStepPage HumaDutPipelineEventBefore HumaDutPipelineTrapBefore HumaDutPipelineTrapRecords.
From Huma Require Import HumaDutPipelineStoreControl HumaDutPipelineStoreBundle.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineIntegerBundle HumaDutPipelineIntegerWalk
 HumaDutPipelineDualWitness HumaDutGprPositiveLookup HumaDutCsrEvent.
From Huma Require Import HumaDutPipelineTranslation HumaDutPipelineAccess HumaDutPipelineRegularBank HumaDutRobDoneSpan HumaDutPipelineSeipContinuous HumaDutPipelineRegularBundle HumaDutPipelineLoadOffsetHit HumaDutPipelineLoadBundle HumaDutPipelineLoadBoundary HumaDutPipelineLoadLocal HumaDutPipelineLoadWrite HumaDutPipelineLoadField HumaDutPipelineImpact HumaDutPipelinePulseFinal HumaDutPipelineFiltered HumaDutPipelineStoreLocal.
From Huma Require Import HumaDutPipelineLoadExtra HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand HumaDutPipelineLoadDeliveryExact HumaDutPipelineLoadFieldMapped
 HumaDutPipelineLoadFlushValue HumaDutPipelineLoadExact.
Module ProofScope.
(* Both results concern the same execution. The first component can be
   used without discharging any of the adapter diagnostics in the second. *)
Theorem legacy start env : exists s,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env s k) /\
 (forall other,DutTrace.legal start env other k ->
   forall j,(j<=k)%nat -> other j=s j) /\
 (DutEnvironment.admissible start env k ->
   (CheckerOnly.requirements env s k -> PhysicalChecker.checked (fst (s k))) /\
   ((forall j,(j<=k)%nat -> Validation.warm env j 4 -> Refinement.prepared env s j) ->
    ((forall j,(j<=k)%nat -> DutTrace.safe (fst (s j))) <->
     (forall j,(j<=k)%nat -> Validation.warm env j 4 -> Refinement.residual env s j)))).
Proof.
 destruct (Validation.execution start env) as [s H].
 exists s. intro k. destruct (H k) as [L [U R]].
 split;[exact L|]. split;[exact U|]. intro A.
 exact (conj (CheckerOnly.check _ _ _ _ (proj1 L A)) (R A)).
Qed.

Import PipelineRetirement.
(* The direct retirement API keeps the two load histories as distinct
   outcomes. The second one is not an assumption at any trace length. *)
Definition exclusions env s k:=exception_free env s k /\ ~prior env s k PipelineConsumer.stale.
Definition walked env s k:=
 exists j,S j=k /\ PipelineClosure.selected env s j /\ PipelineTranslated.context env s j.
Definition open_cycle env s k:=exists r,(r<=k)%nat /\ (program env s r \/ walked env s r) /\
 prior env s r PipelineConsumer.wrap.
(* Direct and translated instructions may be interleaved in one run.
   Each path fixes P by construction. No constructor accepts checked st. *)
Definition routed env s k:=forall j,S j=k -> PipelineClosure.selected env s j ->
 exists P,PipelineClosure.path env s j P /\ P.
Definition scope env s k:=(program env s k /\ exclusions env s k) \/ routed env s k \/
 (walked env s k /\ ~prior env s k PipelineConsumer.stale).
Lemma via_path start env s k:DutTrace.legal start env s k -> routed env s k ->
 PhysicalChecker.checked (fst(s k)).
Proof.
 intros L R. assert (D:PipelineClosure.covered env s k).
   { intros j J E. destruct (R j J E) as [P [X _]]. now exists P. }
   apply (proj2 (PipelineClosure.checker _ _ _ _ L D)).
   intros j J E Q B. destruct (R j J E) as [P [X Y]]. subst k.
   exact (proj1 (PipelineClosure.exact_step _ _ _ _ _ L E B)
     (proj2 (PipelineClosure.exact_step _ _ _ _ _ L E X) Y)).
Qed.
Lemma retirement start env s k:DutTrace.legal start env s k -> scope env s k ->
 PhysicalChecker.checked (fst(s k)) \/ ((program env s k \/ walked env s k) /\ prior env s k PipelineConsumer.wrap).
Proof.
 intros L [[P [A M]]|[R|[W M]]].
 - destruct (PipelineConsumer.step _ _ _ _ L P A) as [B|[V|U]].
   + left. exact B.
   + contradiction.
   + right. exact (conj (or_introl P) U).
 - left. exact (via_path _ _ _ _ L R).
 - pose proof W as (j&J&E&C). subst k.
   destruct (independent env s j) eqn:U.
   + left. exact (PipelineWalkStep.independent_step _ _ _ _ L E C U).
   + destruct (proj1 C) as [N [F I]].
     pose proof (PipelineTranslated.no_irq env s j start L E F I) as T.
     destruct (PipelineWalkStep.classify _ _ _ _ L E C) as [B|[B|B]].
     * now left.
     * exfalso. apply M. exists j. auto.
     * right. split;[now right|]. exists j. auto.
Qed.
Theorem run start env s k:DutTrace.legal start env s k ->
 (forall r,(r<=k)%nat -> scope env s r) ->
 (forall r,(r<=k)%nat -> PhysicalChecker.checked (fst(s r))) \/ open_cycle env s k.
Proof.
 intros L D. induction k as [|k IH].
 - left. intros r R. assert (r=O) by lia. subst r.
   destruct (retirement _ _ _ _ L (D O R)) as [C|[_ [j [J _]]]];[exact C|discriminate].
 - destruct (IH (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))
     (fun r R=>D r ltac:(lia))) as [C|(r&R&X)].
   + destruct (retirement _ _ _ _ L (D (S k) ltac:(lia))) as [B|U].
     * left. intros r R. destruct (Nat.eq_dec r (S k)) as [->|H];[exact B|apply C;lia].
     * right. exists (S k). split;[lia|exact U].
   + right. exists r. split;[lia|exact X].
Qed.
Theorem checked_prefix start env s k:DutTrace.legal start env s k -> (k<=55)%nat ->
 (forall r,(r<=k)%nat -> scope env s r) ->
 forall r,(r<=k)%nat -> PhysicalChecker.checked (fst(s r)).
Proof.
 intros L T D. destruct (run _ _ _ _ L D) as [C|O];[exact C|].
 destruct O as (r&R&_&W). pose proof (PipelineConsumer.earliest _ _ _ W). lia.
Qed.
(* This part has no cycle bound and no LDQ exclusion. A concrete store
   carries the enable, width, mask, and aligned byte-strobe guarantees. *)
Definition stable env s k:=
 PipelineStable.store_signals env s k /\
 (forall n,(n<71)%nat -> ~PipelineStable.pending env s k n ->
   PhysicalEvent.passes (fst(s k)) n) /\
 (PhysicalChecker.checked (fst(s k)) <->
   forall n,(n<71)%nat -> PipelineStable.pending env s k n ->
   PhysicalEvent.passes (fst(s k)) n).
Definition controls env s k:=PipelineStable.controls env s k \/
 (exists j,S j=k /\ PipelineClosure.selected env s j /\ PipelineTranslated.controls env s j).
Lemma walk_stable start env s j:DutTrace.legal start env s (S j) ->
 PipelineClosure.selected env s j -> PipelineTranslated.controls env s j -> stable env s (S j).
Proof.
 intros L E [[N [F I]] [Q [O G]]].
 split;[exact (PipelineTranslated.masks env s j start L E N F I Q O G)|].
 pose proof (PipelineTranslated.no_irq env s j start L E F I) as T.
 pose proof (PipelineTranslated.fixed env s j start L E N F I Q O G) as A.
 split.
 - intros n B U. apply (A n B). intro Y. apply U. exists j. auto.
 - split;[intros H n B _;exact (PipelineStable.checker_port _ _ H B)|].
   intro H. apply PhysicalChecker.collect. intros n B.
   destruct (PipelineStable.affected_dec env s j n) as [Y|Y];[apply (H n B);exists j;auto|exact (A n B Y)].
Qed.
Theorem unbounded start env s k:DutTrace.legal start env s k ->
 forall r,(r<=k)%nat -> controls env s r -> stable env s r.
Proof.
 intros L r R C. pose proof (WbRobRetained.prefix _ _ _ _ r L R) as P.
 destruct C as [C|(j&J&E&X)];[|subst r;exact (walk_stable _ _ _ _ P E X)].
 destruct (PipelineStable.ports _ _ _ _ P C) as [A B].
 exact (conj A (conj B (PipelineStable.complete _ _ _ _ P C))).
Qed.
Lemma direct_controls env s k:program env s k -> exception_free env s k -> PipelineStable.controls env s k.
Proof.
 intros P E j J A. exact (conj (PipelineStable.weaken _ _ _ (P j J A)) (E j J A)).
Qed.
Definition adapter env s k:=
 (forall r,(r<=k)%nat -> forall i,(i<8)%nat -> forall n,(n<4)%nat ->
    DutTrace.guarded (fst(s r)) (MatchDiag.report i n)) /\
 (forall r,(r<=k)%nat -> DutTrace.guarded (fst(s r)) (nth 112 assert_ports (0,0))) /\
 (forall r,(r<=k)%nat -> forall u,(u<16)%nat -> DutTrace.guarded (fst(s r)) (MemReady.port u)) /\
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> PhysicalChecker.checked (fst(s r)) /\
    ~PipelineDiagnostics.conflict env s r)).
Theorem reduce start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k -> adapter env s k.
Proof.
 intros L N.
 assert (M:forall r,(r<=k)%nat -> StqFastTypeQNoA.rv32im s r).
 { intros r R t i T. apply N. lia. }
 split;[intros r R;exact (PipelineFtqFault.ports _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R) (M r R))|].
 split.
 - intros r R. exact (PipelineDiagnostics.gpr _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R) ltac:(intros t i T;apply N;lia)).
 - split;[intros r R;exact (PipelineDiagnostics.memory_ports _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R) (M r R))|].
   split;intros H r R;specialize (H r R);
     pose proof (WbRobRetained.prefix _ _ _ _ r L R) as P;
     rewrite (Safety.split_ports _ _ _ _ P),(PipelineDiagnostics.adapter _ _ _ _ P (M r R)) in *;
     exact H.
Qed.
(* Only the affected ports at the consumer of a possible same-epoch
   return need a separate argument. No bound or exclusion on wrap. *)
Definition retry env s r:=prior env s r PipelineConsumer.wrap ->
 forall n,(n<71)%nat -> PipelineStable.pending env s r n ->
 PhysicalEvent.passes (fst(s r)) n.
Lemma selected_check start env s r:DutTrace.legal start env s r -> scope env s r ->
 (PhysicalChecker.checked (fst(s r)) <-> retry env s r).
Proof.
 intros L D. split.
 - intros H _ n T _. exact (PipelineStable.checker_port _ _ H T).
 - intro H. destruct (retirement _ _ _ _ L D) as [X|[P W]];[exact X|].
   destruct D as [[D [A _]]|[R|[(j&J&E&C) _]]].
   + exact (proj2 (PipelineStable.complete _ _ _ _ L (direct_controls _ _ _ D A)) (H W)).
   + exact (via_path _ _ _ _ L R).
   + subst r. exact (proj2 (proj2 (proj2 (walk_stable _ _ _ _ L E
       (PipelineTranslated.weaken _ _ _ C)))) (H W)).
Qed.
(* No warm-up or PC equality is required. All adapter failures are
   classified by the two line-boundary cases and the trap conflict. *)
Definition obligations env s k:=forall r,(r<=k)%nat ->
 ((55<r)%nat -> retry env s r) /\ ~PipelineDiagnostics.conflict env s r.
Theorem safety start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k -> (forall r,(r<=k)%nat -> scope env s r) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <-> obligations env s k).
Proof.
 intros L N D. rewrite (proj2 (proj2 (proj2 (reduce _ _ _ _ L N)))).
 split;intros H r B;destruct (H r B) as [G A];split;try exact A.
 - intro T. exact (proj1 (selected_check _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L B) (D r B)) G).
 - apply (proj2 (selected_check _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L B) (D r B))).
   intro X. exact (G (PipelineConsumer.earliest _ _ _ X) X).
Qed.
(* Both histories must exhibit distinct actual response values at WB3.
   Keep the concrete consumer, the slot and the response cycle together. *)
Definition recycled env s j:= PipelineConsumer.risk env s j (fun a q=>
 PipelineLoadEqual.different (fst(s(S(S a)))) q /\
 PipelineLoadHazard.wraps env s a q /\ PipelineEpochScan.scan s q a=true /\ PipelineEpochService.delay s a).
Lemma recycle env s j:PipelineConsumer.wrap env s j -> recycled env s j.
Proof.
 intros (a&q&T&R&C&B&W). exists a,q. refine (conj T (conj R (conj C (conj _ W)))).
 unfold PipelineEpochScan.bad in B. apply andb_true_iff in B as [_ X].
 exact (proj1 (PipelinePulseCheck.conflict_spec _ _) X).
Qed.
Definition collision env s k:=prior env s k PipelineConsumer.stale \/ prior env s k recycled.
(* A selected instruction is classified by its encoding and the translation
   mechanism. The interrupt arbiter is checked separately at its input. *)
Definition route env s j:=
 let old:=fst(s j) in
 let i:=Slots.slot (env(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 CsrIrq.taken old=false -> PipelineFenceRetire.operation env s j \/ Bus.word old 89879=0 /\
 (PipelineLoadBoundary.operation env s j \/ (PipelineDirect.direct old /\ opcode env s j) \/
 (PipelineWalk.request env s j i x /\ PipelineTranslated.operation env s j)).
Definition instructions env s k:=forall j,S j=k -> PipelineClosure.selected env s j -> route env s j.
Definition divergence env s k:=
 exists j,S j=k /\ PipelineClosure.selected env s j /\
 (PipelineIrqAdmits.missed (fst(s j)) \/ mismatch env s j).
Lemma classify start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k -> instructions env s k -> ~divergence env s k ->
 ~collision env s k -> PhysicalChecker.checked (fst(s k)) \/ scope env s k.
Proof.
 intros L N D G X0.
 assert (M:~prior env s k PipelineConsumer.stale) by (intro V;exact (X0 (or_introl V))).
 assert (A:exception_free env s k).
 { intros j J E X. apply G. exists j. auto. }
 destruct k as [|j].
 - right;left. split;[intros j J;discriminate|exact (conj A M)].
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (ReadTrace.active_dec _ _ H) as [B|B].
   2:{ right;left. split;[|exact (conj A M)]. intros t T E. injection T as ->.
       exfalso. exact (B (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)). }
   pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
   destruct (CsrIrq.taken (fst(s j))) eqn:T.
   + right;left. split;[|exact (conj A M)]. intros t J. injection J as ->. intros _ F. congruence.
   + assert (I:IrqWinner.admits (fst(s j))).
     { apply PipelineIrqAdmits.exact. intro X. apply G. exists j. auto. }
     destruct (D j eq_refl E T) as [Fence|Regular].
     { left. exact (PipelineFenceRetire.retire _ _ _ _ L E ltac:(intros a b V;apply N;lia) I T Fence (A j eq_refl E)). }
     destruct Regular as [F [[K [D0 U]]|[[U O]|[W O]]]].
     * left. destruct (PipelineLoadBoundary.classify _ _ _ _ L E N F I K D0 (A j eq_refl E) U)
          as [C|[Y [V|V]]];[exact C| |].
       -- exfalso. apply M. exists j. auto.
       -- exfalso. apply X0. right. exists j.
          exact (conj eq_refl (conj E (conj T (conj Y (recycle _ _ _ V))))).
     * right;left. split;[|exact (conj A M)]. intros t J. injection J as ->. intros _ _.
       exact (conj (conj N (conj F I)) (conj U O)).
     * right;right;right. split;[|exact M]. exists j. split;[reflexivity|].
       exact (conj E (conj (conj N (conj F I)) (conj W (conj O (A j eq_refl E))))).
Qed.
Theorem isa start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 instructions env s k -> ~divergence env s k -> ~collision env s k ->
 PhysicalChecker.checked (fst(s k)).
Proof.
 intros L N D G M.
 destruct (classify _ _ _ _ L N D G M) as [Y|Y];[exact Y|].
 destruct (retirement _ _ _ _ L Y)
   as [C|[_ (j&J&E&T&U&W)]];[exact C|].
 exfalso. apply M. right. exists j. exact (conj J (conj E (conj T (conj U (recycle _ _ _ W))))).
Qed.
Theorem verified start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 (forall r,(r<=k)%nat -> instructions env s r /\ ~divergence env s r /\ ~collision env s r) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> ~PipelineDiagnostics.conflict env s r)).
Proof.
 intros L N H. rewrite (proj2 (proj2 (proj2 (reduce _ _ _ _ L N)))).
 split;[intros A r R;exact (proj2 (A r R))|].
 intros A r R. destruct (H r R) as [D [G M]]. split;[|exact (A r R)].
 exact (isa _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R) ltac:(intros a b T;apply N;lia) D G M).
Qed.

Theorem previous_execution start env:exists s,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env s k) /\
 (forall other,DutTrace.legal start env other k -> forall j,(j<=k)%nat -> other j=s j) /\
 (DutEnvironment.admissible start env k ->
  (StqFastTypeQNoA.rv32im s k -> adapter env s k) /\
  (forall r,(r<=k)%nat -> controls env s r -> stable env s r) /\
  (PipelineClosure.covered env s k ->
    (PhysicalChecker.checked (fst(s k)) <-> PipelineClosure.accepted env s k)) /\
  (program env s k -> (k<=20)%nat ->
    (PhysicalChecker.checked (fst(s k)) <-> exception_free env s k)) /\
  (StqFastTypeQNoA.rv32im s k -> (forall r,(r<=k)%nat -> scope env s r) ->
   ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <-> obligations env s k))).
Proof.
 destruct (Validation.execution start env) as [s H]. exists s. intro k.
 destruct (H k) as [A [U _]]. split;[exact A|]. split;[exact U|].
 intro V. pose proof (proj1 A V) as L.
 split;[exact (reduce _ _ _ _ L)|].
 split;[exact (unbounded _ _ _ _ L)|].
 split;[exact (PipelineClosure.checker _ _ _ _ L)|].
 split;[exact (early _ _ _ _ L)|]. exact (safety _ _ _ _ L).
Qed.
Definition sync env s j:=
 PipelineClosure.selected env s j /\ CsrIrq.taken (fst(s j))=false /\ CsrIrq.synchronous (fst(s j))=true.
Definition events (env:nat->State) (s:nat->IFF) j:=
 ~PipelineIrqAdmits.missed (fst(s j)) /\
 (CsrIrq.taken (fst(s j))=false ->
  CsrIrq.synchronous (fst(s j))=LoadLogic.flag (fst(s(S j))) 99521) /\
 (CsrIrq.taken (fst(s j))=true -> ~PipelineTrapTop.irq_gap (env j) (fst(s j))).
Lemma event_check start env s j:DutTrace.legal start env s (S j) ->
 PipelineClosure.selected env s j -> PhysicalChecker.checked (fst(s(S j))) -> events env s j.
Proof.
 intros L E C.
 destruct (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
  (conj (PipelineStable.checker_port _ 25%nat C ltac:(lia))
        (PipelineStable.checker_port _ 26%nat C ltac:(lia)))) as [I T].
 split.
 2:{ split;[exact T|]. intros Taken Gap.
     exact (PipelineTrapTop.complete _ _ _ _ L Taken C (conj E Gap)). }
 apply PipelineIrqAdmits.exact.
 exact (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) I).
Qed.
Lemma event_arb start env s j:DutTrace.legal start env s (S j) ->
 PipelineClosure.selected env s j -> events env s j ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))).
Proof.
 intros L E [M [A _]]. exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ _ L E)
   (proj2 (PipelineIrqAdmits.exact _) M)) A).
Qed.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelineStoreSplit HumaDutPipelinePulseEvidence.
From Huma Require Import HumaDutPipelineLoadFinalSample.
From Huma Require Import HumaDutPipelineBranchDelta HumaDutPipelineBranchCross HumaDutPipelineStoreCross HumaDutPipelineStoreExtra HumaDutPipelineBranchBundle HumaDutPipelineBranch HumaDutPipelineStoreBefore.
From Huma Require Import HumaDutPipelineIntegerMultiply HumaDutPipelineIntegerMonotone HumaDutPipelineIntegerCross HumaDutPipelineIntegerDelta HumaDutPipelineIntegerGrant HumaDutPipelineIntegerConstant HumaDutPipelineIntegerConflict HumaDutPipelineDirect.
Definition consumers (env:nat->State) (s:nat->IFF) (j:nat):=
 let x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))) in
 (GprPositiveLookup.encoding x -> PipelineIntegerMultiply.check env s j) /\
 (PipelineBranch.supported x -> PipelineBranchDelta.check env s j) /\
 (StqProtocol.stores (LoadHistory.key x)=true -> PipelineStoreExtra.address_ok env s j /\ PipelineStoreExtra.data_ok env s j) /\
 (LoadHistory.loads (LoadHistory.key x)=true ->
  ~PipelineLoadExtra.harmful env s j).
From Huma Require Import HumaDutPipelineRetirement HumaDutAddMove HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineConsumerTwin HumaDutPipelineImpact.
Lemma consumer_forward start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 (PipelineFiltered.dependent env s j -> CsrIrq.arbitration (fst(s j)) (fst(s(S j)))) ->
 (PipelineImpact.affected env s j -> PipelineFiltered.consumers env s j) ->
 consumers env s j.
Proof.
 intros L N E T Arb H.
 - split.
   + intros K Fx Cross NF. pose proof (PipelineIntegerCross.original env s j Cross) as Bad.
     pose proof (PipelineIntegerConflict.original _ _ _ (PipelineIntegerGrant.broad _ _ _ Bad)) as C.
     pose proof (PipelineConsumer.arithmetic _ _ _ _ L N
       (PipelineDualWitness.refine_collision _ _ _ _ L E N C)) as Hit.
     assert (Dep:PipelineRetirement.independent env s j=false).
     { destruct (PipelineRetirement.independent env s j) eqn:B;[|reflexivity].
       exfalso. apply NF. unfold PipelineDirect.free.
       unfold PipelineRetirement.independent in B;cbv zeta in B.
       set (x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) in *.
       destruct (Z.eq_dec (bitSlice x 7 12) 0) as [R|R];[now left|right].
       rewrite (proj2 (Z.eqb_neq _ _) R) in B. split;intro O;rewrite O in B.
       - change ((bitSlice x 15 20 =? 0)=true) in B. left;now apply Z.eqb_eq.
       - change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in B.
         now rewrite andb_true_iff,!Z.eqb_eq in B. }
     refine (proj1 (PipelineIntegerMultiply.exact _ _ _ _ L E N K T (Arb (conj Hit Dep))) _ Fx Cross NF). intros _ _ _.
     refine (proj1 (PipelineIntegerMonotone.exact _ _ _ _ L E N K T (Arb (conj Hit Dep))) _ Fx Cross NF). intros _ _ _.
     apply (proj1 (PipelineIntegerDelta.grant _ _ _ _ L E N K T (Arb (conj Hit Dep)) NF)).
     exact (proj1 (PipelineIntegerGrant.exact _ _ _ _ L E N K T (Arb (conj Hit Dep)) NF)
       (proj1 (H Hit) K C NF)).
   + split.
     * intro K. apply (proj1 (iff_trans (PipelineBranchCross.exact _ _ _ _ L E N T K) (PipelineBranchDelta.exact _ _ _ _ L E N T K))). apply (PipelineBranchBundle.restrict _ _ _ _ L E N T K). intro C. exact (proj1 (proj2 (H (PipelineConsumer.control _ _ _ _ L N
         (PipelineBruBusyWitness.refine_collision _ _ _ _ L E N C)))) K C).
     * split.
       -- intro K. apply (proj1 (iff_trans (PipelineStoreCross.exact _ _ _ _ L E N) (PipelineStoreExtra.exact env s j))). apply (PipelineStoreLocal.restrict _ _ _ _ L E N T K).
          { intros (a&b&R&F). apply Arb. split.
            - exact (PipelineConsumer.store _ _ _ K
                (ex_intro _ a (ex_intro _ b (conj R (or_introl F))))).
            - unfold PipelineRetirement.independent. cbv zeta.
              rewrite (StqFastTypeStore.store_opcode _ K).
              destruct F as [NZ _]. unfold AddMove.version in NZ.
              destruct (bitSlice _ 15 20 =? 0) eqn:Z;[cbn in NZ;lia|reflexivity]. }
          split;intro W;destruct W as (a&b&R&F).
          ++ pose proof (PipelineConsumer.store _ _ _ K
               (ex_intro _ a (ex_intro _ b (conj R (or_introl F))))) as A.
             exact (proj1 (proj1 (proj2 (proj2 (H A))) K)
               (ex_intro _ a (ex_intro _ b (conj R F)))).
          ++ pose proof (PipelineConsumer.store _ _ _ K
               (ex_intro _ a (ex_intro _ b (conj R (or_intror F))))) as A.
             exact (proj2 (proj1 (proj2 (proj2 (H A))) K)
               (ex_intro _ a (ex_intro _ b (conj R F)))).
       -- intros K Bad. pose proof (PipelineLoadFieldOperand.original _ _ _ (PipelineLoadExtra.changed _ _ _ Bad)) as W.
          pose proof (Arb (PipelineFiltered.exposed _ _ _ K W)) as A.
          refine (proj1 (PipelineLoadExtra.exact _ _ _ _ L E N T K A) _ Bad).
          apply (proj2 (PipelineFiltered.load_address _ _ _ _ L E N T A K)).
          exact (proj2 (proj2 (proj2 (H (PipelineConsumer.load _ _ _ K W)))) K W).
Qed.
Lemma local_forward start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 (PipelineFiltered.dependent env s j -> CsrIrq.arbitration (fst(s j)) (fst(s(S j)))) ->
 (PipelineFiltered.outputs env s j ->
  PipelineLoadFinalSample.delivery env s j /\ consumers env s j).
Proof.
 intros L N E T Arb. rewrite PipelineFiltered.expand, (PipelineLoadFinalSample.all _ _ _ _ L E N T).
 - intros [D H]. exact (conj D (consumer_forward _ _ _ _ L N E T Arb H)).
Qed.
Lemma consumer_back start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))) ->
 consumers env s j -> PipelineFiltered.consumers env s j.
Proof.
 intros L N E T A [G [B R]].
   exact (conj (fun K=>proj2 (iff_trans (PipelineIntegerConstant.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerDelta.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerCross.exact _ _ _ _ L E N) (iff_trans (PipelineIntegerMonotone.exact _ _ _ _ L E N K T A) (PipelineIntegerMultiply.exact _ _ _ _ L E N K T A))))) (G K))
     (conj (fun K=>proj2 (PipelineBranchBundle.filtered _ _ _ _ L E N T K A) (proj2 (iff_trans (PipelineBranchCross.exact _ _ _ _ L E N T K) (PipelineBranchDelta.exact _ _ _ _ L E N T K)) (B K)))
       (conj (fun K=>PipelineStoreLocal.recover _ _ _ _ L E N T K A (proj2 (iff_trans (PipelineStoreCross.exact _ _ _ _ L E N) (PipelineStoreExtra.exact env s j)) (proj1 R K)))
          (fun K _=>proj1 (PipelineFiltered.load_address _ _ _ _ L E N T A K)
            (proj2 (PipelineLoadExtra.exact _ _ _ _ L E N T K A)
              (proj2 R K)))))).
Qed.
From Huma Require Import HumaDutPipelinePulseOrigin HumaDutPipelineIntegerReplay HumaDutPipelineRegisterReference HumaDutPipelineWakeFind.
Definition crossing (env:nat->State) (s:nat->IFF) j:=
 let i:=Slots.slot (env(S j)) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 exists b t h z k d,let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 PipelineConsumer.source env s j t (snd v) k /\ (S k<j)%nat /\ snd v<>0 /\ (h<k /\ z<18)%nat /\ PipelineWakeFind.pulse s t (snd v) h d z /\ PipelinePulseOrigin.conflict s h z d /\
 PipelineIntegerWbCross.changed s (PipelineWakeFind.stamp h z) k (fst v) d (snd v).
Lemma crossing_needed env s j:(crossing env s j -> consumers env s j) -> consumers env s j.
Proof.
 intro H. split.
 - intros K F A N. refine (proj1 (H _) K F A N).
   destruct A as (t&m&p&u&q&B&Age&_&U&_&_&Q&G&b&h&d&z&Op&V&Y&W&J&C&D).
   exists b,t,h,z,q,d. pose proof (PipelineIntegerGrant.age _ _ _ _ _ _ Q).
   split;[exact (PipelineConsumer.execute env s j t m q b B (or_introl (conj Op (ex_intro _ u (conj U G)))) V)|].
   split;[lia|]. pose proof (conj J C) as Cf. split;[intro Z;exact (Z.lt_neq _ _ (proj1 V) (eq_sym Z))|exact (conj Y (conj W (conj Cf D)))].
 - split.
   + intros K S0 C. refine (proj1 (proj2 (H _)) K S0 C).
     destruct C as (t&m&u&q&b&p&n&z&B&[O Age]&Path&Op&V&Y&W&J&Cf&_&D&_).
     exists b,t,p,z,q,n. split;[exact (PipelineConsumer.execute env s j t m q b B (or_intror (conj Op (ex_intro _ u (conj O Path)))) V)|].
     split;[exact Age|]. pose proof (conj J Cf) as Both. clear Cf. rename Both into Cf. split;[intro Z;exact (Z.lt_neq _ _ (proj1 V) (eq_sym Z))|exact (conj Y (conj W (conj Cf D)))].
   + split.
     * intro K. split.
       -- intros a b R V k l U Hit h d z Y W Cf D.
          refine (proj1 (proj1 (proj2 (proj2 (H _))) K) a b R V k l U Hit h d z Y W Cf D).
          exists false,(Nat.pred a),h,z,k,d. split;[exact (PipelineConsumer.address env s j a b k l K R V U)|].
          split;[exact (proj2 (proj1 U))|]. split;[intro Z;exact (Z.lt_neq _ _ (proj1 V) (eq_sym Z))|exact (conj Y (conj W (conj Cf D)))].
       -- intros a b R V k l U Hit h d z Y W Cf D.
          refine (proj2 (proj1 (proj2 (proj2 (H _))) K) a b R V k l U Hit h d z Y W Cf D).
          exists true,(Nat.pred a),h,z,k,d. split;[exact (PipelineConsumer.payload env s j a b k l K R V U)|].
          split;[exact (proj2 (proj1 U))|]. exact (conj V (conj Y (conj W (conj Cf D)))).
     * intros K Bad. refine (proj2 (proj2 (proj2 (H _))) K Bad).
       destruct Bad as (k&b&t&a&m&l&R&V&_&p&d&z&Y&W&Cf&D&_).
       exists false,t,p,z,(Nat.pred a),d. split;[exact (PipelineConsumer.load_base env s j k b t a m l K R V)|].
       pose proof R as [[Time _] [[_ [_ [Age _]]] _]]. split;[lia|]. exact (conj V (conj Y (conj W (conj Cf D)))).
Qed.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutPipelineLoadTwin HumaDutPipelineLoadHazard HumaDutPipelineEpochScan HumaDutPipelineEpochService HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineIntegerWbData HumaDutPipelineLoadEqual HumaDutPipelineLoadBits HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow.
Lemma dual_slot s p u n v q:
 (p<u)%nat -> 0<=q<64 -> PipelineIntegerWbData.conflict s p u n v q ->
 PipelineIntegerReplay.merged s p v<>PipelineIntegerReplay.merged s u v -> NpcDeepLdAg.sent (fst(s p)) q=true /\ LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\
 NpcDeepLdKeep.state (fst(s p)) q=9 /\ PipelineLoadEqual.different (fst(s p)) q.
Proof.
 intros T Q (H&B&_&tail&List&Or&_) D. destruct (proj1 H p ltac:(lia)) as [P [I _]].
 refine (conj _ (conj I (conj B _))).
 - unfold NpcDeepLdAg.sent. unfold NpcDeepLdWindow.present in P. unfold NpcDeepLdKeep.state in B. rewrite P,B. reflexivity.
 - rewrite Or in D. destruct (PipelineIntegerWbCross.witness _ _ D) as (b&Y&X).
   assert (A:In (PipelineIntegerReplay.merged s u v) (PipelineLoadBits.responses (fst(s p)) q)) by (rewrite List;now left).
   assert (C:In b (PipelineLoadBits.responses (fst(s p)) q)) by (rewrite List;now right).
   apply in_map_iff in A as (r&R&Pr). apply in_map_iff in C as (f&F&Pf).
   exists r,f. split;[exact Pr|]. split;[exact Pf|]. rewrite R,F. exact X.
Qed.
Definition linked_crossing (env:nat->State) (s:nat->IFF) j:=
 let i:=Slots.slot (env(S j)) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 exists b t h z k d a q,let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 PipelineConsumer.source env s j t (snd v) k /\ snd v<>0 /\
 (S k<j /\ h<k /\ z<18 /\ PipelineWakeFind.stamp h z=S(S a) /\ 17<=S(S a) /\ S(S a)+3<=j)%nat /\
 PipelineWakeFind.pulse s t (snd v) h d z /\
 PipelineIntegerWbCross.changed s (S(S a)) k (fst v) d (snd v) /\
 (exists u,(k<=u<fst v)%nat /\ PipelineIntegerWbData.conflict s (S(S a)) u d (snd v) q /\
 PipelineIntegerReplay.merged s (S(S a)) (snd v)<>PipelineIntegerReplay.merged s u (snd v)) /\
 0<=q<64 /\ LdOwnerRead.index (fst(s(S(S a)))) q=Z.of_nat d /\
 PipelineLoadTwin.twin (fst(s(S(S a)))) d (snd v) /\
 (PipelineLoadHazard.incident env s a q \/
 (PipelineLoadHazard.wraps env s a q /\ PipelineEpochScan.scan s q a=true /\ PipelineEpochService.delay s a)).
Lemma link_crossing start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 crossing env s j -> linked_crossing env s j.
Proof.
 intros L N E (b&t&h&z&k&d&R&J&NZ&[P Z]&Y&[Time C]&Changed).
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
 pose proof (PipelineConsumerTwin.power _ _ _ _ L N E _ _ _ _ _ _ R (conj J P) Y) as Power.
 destruct (PipelineWakeFind.selected start env s (S j) t _ h d z L NA ltac:(lia) Power Z Y) as [U [_ [y M]]].
 destruct (PipelineWakeFind.stamp h z) as [|[|a]] eqn:A;try lia.
 pose proof Changed as (_&_&u&q&Range&Q&Data&_&_&Ne).
 destruct (dual_slot s (S(S a)) u d _ q ltac:(lia) Q Data Ne) as (Sent&Idx&State&Diff).
 pose proof (PipelineLoadTwin.both start env s (S j) (S(S a)) d _ y q L NA ltac:(lia) M Q Sent Idx State Diff) as Twin.
 exists b,t,h,z,k,d,a,q. refine (conj R (conj NZ (conj _ (conj Y (conj Changed (conj (ex_intro _ u (conj Range (conj Data Ne))) (conj Q (conj Idx (conj Twin _))))))))).
 - lia.
 - pose proof (WbRobRetained.prefix _ _ _ _ (S(S a)) L ltac:(lia)) as K.
   destruct (PipelineLoadHazard.trace start env s a q K ltac:(intros r w B;apply NA;lia) Q Sent State Diff) as [F [B|B]].
   + left. exact (conj Sent (conj State (conj Diff (conj F B)))).
   + right. assert (W:PipelineLoadHazard.wraps env s a q) by exact (conj Sent (conj State (conj F B))).
     pose proof (DutEdge.previous _ _ _ _ K) as Prev.
     assert (I:StqFastTypeQPlain.no_atomic s (S a)) by (intros r w H;apply NA;lia).
     exact (conj W (conj (PipelineEpochScan.found _ _ _ _ _ Prev I Q W)
       (PipelineEpochService.necessary _ _ _ _ _ Prev I Q W))).
Qed.
From Huma Require Import HumaDutPipelineRecentBranch HumaDutPipelineRecentMemory.
From Huma Require Import HumaDutPipelineRecentInteger.
From Huma Require Import HumaDutPipelineImmSaturated HumaDutPipelineRegSaturated HumaDutPipelineBranchSaturated HumaDutPipelineMemoryRisk HumaDutPipelineRecentPair.
Lemma crossing_alarm start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 crossing env s j -> PipelineRecentPair.alarm env s j=true.
Proof.
 intros L N E (b&t&h&z&k&d&R&J&_&[P Z]&Y&[Time _]&C).
 exact (PipelineRecentPair.detected _ _ _ _ L E N t d h z k b R ltac:(lia) Y C).
Qed.
Definition at_risk env s j:=PipelineRetirement.independent env s j=false -> linked_crossing env s j -> PipelineRecentPair.alarm env s j=true -> PipelineRecentBranch.closed env s j=false -> PipelineRecentMemory.closed env s j=false -> PipelineRecentInteger.closed env s j=false -> PipelineImmSaturated.closed env s j=false -> PipelineRegSaturated.closed env s j=false -> PipelineBranchSaturated.closed env s j=false -> PipelineMemoryRisk.closed env s j=false -> consumers env s j.
Lemma recover_consumers start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))) ->
 at_risk env s j -> consumers env s j.
Proof.
 intros L N E T A H. apply (consumer_forward _ _ _ _ L N E T (fun _=>A)).
 intro D. destruct (PipelineRetirement.independent env s j) eqn:B.
 - exact (PipelineFiltered.independent _ _ _ B).
 - apply (consumer_back _ _ _ _ L N E T A). apply crossing_needed. intro C.
   apply (proj2 (PipelineRecentBranchRisk.exact _ _ _ _ L E N T)). intro Br.
   apply (proj2 (PipelineRecentMemory.exact _ _ _ _ L E N)). intro Mem.
   apply (proj2 (PipelineRecentInteger.exact _ _ _ _ L E N T A)). intro W.
   apply (proj2 (PipelineImmRisk.exact _ _ _ _ L E N T A)). intro Z.
   apply (proj2 (PipelineRegRisk.exact _ _ _ _ L E N T A)). intro Y.
   apply (proj2 (PipelineBranchRisk.exact _ _ _ _ L E N T)). intro X.
   apply (proj2 (PipelineMemoryRisk.exact env s j)).
   exact (H B (link_crossing _ _ _ _ L N E C) (crossing_alarm _ _ _ _ L N E C) Br Mem W Z Y X).
Qed.
Lemma local_outputs start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))) ->
 (PipelineFiltered.outputs env s j <->
  PipelineLoadFinalSample.delivery env s j /\ consumers env s j).
Proof.
 intros L N E T A. split;[exact (local_forward _ _ _ _ L N E T (fun _=>A))|].
 rewrite PipelineFiltered.expand,(PipelineLoadFinalSample.all _ _ _ _ L E N T).
 - intros [D [G [B R]]]. split;[exact D|]. intros _.
   exact (consumer_back _ _ _ _ L N E T A (conj G (conj B R))).
Qed.
Definition regular_result (env:nat->State) (s:nat->IFF) (j:nat):=
 PipelineEventBefore.terminal (env j) (fst(s j)) (Slots.slot (env(S j))) /\
 (PipelineLoadPortFree.delivery env s j /\ consumers env s j).
Lemma regular_outputs start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 ~PipelineConsumerTwin.exposed env s j ->
 (LoadHistory.loads (LoadHistory.key (GprOriginMatch.insn
    (GprOrigin.source s j (Slots.slot (env(S j))))))=true ->
  PipelineLoadFinalSample.uncontested env s j) ->
 PipelineFiltered.outputs env s j.
Proof.
 intros L N E T H D.
 split;[|intro A;exact (False_rect _ (H (PipelineConsumerTwin.necessary _ _ _ _ L N E A)))]. intro K.
 exact (PipelineLoadFinalSample.automatic _ _ _ _ L E ltac:(intros u v W;apply N;lia) T K (D K)).
Qed.
Theorem regular_quiet start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 ~PipelineConsumerTwin.exposed env s j ->
 (LoadHistory.loads (LoadHistory.key (GprOriginMatch.insn
    (GprOrigin.source s j (Slots.slot (env(S j))))))=true ->
  PipelineLoadFinalSample.uncontested env s j) ->
 (regular_result env s j <-> PipelineEventBefore.terminal (env j) (fst(s j)) (Slots.slot (env(S j)))).
Proof.
 intros L N E T H D. split;[exact (@proj1 _ _)|].
 intro P. split;[exact P|]. split.
 - intro K. left. exact (D K).
 - exact (proj2 (local_forward _ _ _ _ L N E T (fun C=>False_rect _ (H (PipelineConsumerTwin.necessary _ _ _ _ L N E C))) (regular_outputs _ _ _ _ L N E T H D))).
Qed.
Lemma aligned_outputs start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))) ->
 (PipelineFiltered.outputs env s j <->
   PipelineLoadPortFree.delivery env s j /\ consumers env s j).
Proof.
 intros L N E T A. rewrite (local_outputs _ _ _ _ L N E T A),
   (PipelineLoadFinalSample.normalize _ _ _ _ L E N T A).
 split;intros [D C];split;try exact C;intro K;
 pose proof (proj2 (PipelineLoadExtra.exact _ _ _ _ L E N T K A)
   (proj2 (proj2 (proj2 C)) K)) as Addr.
 - right. exact (proj1 (PipelineLoadPortFree.aligned _ _ _ _ L E N T A K Addr) (D K)).
 - destruct (D K) as [U|U].
   + exact (proj1 (PipelineLoadFinalSample.result _ _ _ _ L E N T A K) (PipelineLoadFinalSample.automatic _ _ _ _ L E ltac:(intros u v W;apply N;lia) T K U)).
   + exact (proj2 (PipelineLoadPortFree.aligned _ _ _ _ L E N T A K Addr) U).
Qed.
Lemma regular start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 events env s j -> PipelineRegular.operation env s j ->
 (PhysicalChecker.checked (fst(s(S j))) <-> regular_result env s j /\ PipelineWalkReport.report env s j).
Proof.
 intros L N E V Q. pose proof (event_arb _ _ _ _ L E V) as A.
 rewrite (PipelineRegularBank.checker _ _ _ _ L E N (proj1 Q) (proj2 Q)).
 unfold PipelineRegularBank.conditions,PipelineRegularBundle.conditions,regular_result,PipelineFiltered.result.
 rewrite (PipelineEventBefore.required _ _ _ _ L E), (aligned_outputs _ _ _ _ L N E (proj1 Q) A). tauto.
Qed.
Definition csr_operation env s j:=PipelineClosure.selected env s j /\ LdEnable.trap (fst(s j))=false /\
 CsrPathRequest.candidate (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))))=true.
Lemma csr_operation_exact start env s j:DutTrace.legal start env s (S j) ->
 csr_operation env s j -> PipelineZicsrRetire.operation env s j.
Proof.
 intros L (E&T&K). exact (conj E (conj T (conj K (fun _=>
   PipelineIllegalTrace.retired PipelineIllegalEdge.capture _ _ _ _ _ L E T K)))).
Qed.
Definition event_result (env:nat->State) (s:nat->IFF) j:=
 let old:=fst(s j) in
 if CsrIrq.taken old then ~PipelineTrapTop.irq_gap (env j) old
 else PipelineIrqAdmits.request old=false /\
      (CsrIrq.synchronous old=false -> PipelineAccess.allowed env s j).
Lemma project_events start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j -> events env s j -> event_result env s j.
Proof.
 intros L N E V. pose proof (event_arb _ _ _ _ L E V) as Arb. destruct V as [M [A G]]. unfold event_result;cbv zeta.
 destruct (CsrIrq.taken (fst(s j))) eqn:I.
 - exact (G eq_refl).
 - split.
   + exact (proj1 (PipelineIrqAdmits.ordinary _ _ _ _ _ L E I)
       (proj2 (PipelineIrqAdmits.exact _) M)).
   + intro Z. exact (PipelineAccess.forward _ _ _ _ L E N
       (proj2 (orb_false_iff _ _) (conj I Z)) M Arb).
Qed.
Lemma restore_events start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j -> event_result env s j ->
 (sync env s j -> PipelineTrapBefore.report env s j) -> events env s j.
Proof.
 intros L N E D R. unfold event_result in D;cbv zeta in D.
 destruct (CsrIrq.taken (fst(s j))) eqn:I.
 { split.
   - intro X. destruct (proj1 (PipelineIrqAdmits.reference_only _ _ _ _ _ L E) X) as [Y _].
     congruence.
   - split;[intro U;congruence|exact (fun _=>D)]. }
 destruct D as [M A].
 pose proof (proj1 (PipelineIrqAdmits.exact _) (proj2 (PipelineIrqAdmits.ordinary _ _ _ _ _ L E I) M)) as No.
 split;[exact No|].
 split;[|intro U;congruence]. intros _.
 destruct (CsrIrq.synchronous (fst(s j))) eqn:S0; symmetry.
 - exact (PipelineTrapBefore.raised _ _ _ _ L E ltac:(intros a b U;apply N;lia) I No S0 (R (conj E (conj I S0)))).
 - pose proof (proj2 (PipelineAccess.exact _ _ _ _ L E N
     (proj2 (orb_false_iff _ _) (conj I S0)) No) (A eq_refl)) as Arb.
   now rewrite <-(proj2 Arb I).
Qed.
Definition return_result (env:nat->State) (s:nat->IFF) (j:nat):=
 let old:=fst(s j) in let x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))) in
 PipelineReturnNext.aligned old x /\
 PipelineReturnBits.agrees (x=?0x30200073) (Bus.word old 235490).
Definition csr_result:=PipelineZicsrIdle.result.
Lemma csr_report start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> PipelineZicsrRetire.operation env s j -> PipelineZicsrPermit.normal env s j ->
 (PipelineZicsrRetire.injection env s j /\ PipelineZicsrReturn.returned env s j <-> csr_result env s j).
Proof.
 intros L N O Y. exact (iff_trans (PipelineZicsrBefore.report _ _ _ _ L) (iff_trans (PipelineZicsrEndpoints.exact _ _ _ _ L N O Y) (PipelineZicsrIdle.exact _ _ _ _ L N O Y))).
Qed.
Definition retired_event (env:nat->State) (s:nat->IFF) j:=
 let old:=fst(s j) in
 if CsrIrq.taken old then PipelineEventBefore.interrupt (env j) old
 else PipelineIrqAdmits.request old=false /\
      if CsrIrq.synchronous old then True
      else PipelineAccess.allowed env s j /\ PipelineTranslation.records env s j.
Lemma retired_event_exact start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 (retired_event env s j <-> event_result env s j /\
   (CsrIrq.taken (fst(s j))=false -> CsrIrq.synchronous (fst(s j))=false -> PipelineWalkReport.report env s j)).
Proof.
 intros L N E. unfold retired_event,event_result;cbv zeta.
 destruct (CsrIrq.taken (fst(s j))) eqn:I.
 { rewrite (PipelineEventBefore.irq _ _ _ _ L E I). split;[intro H;split;[exact H|discriminate]|intros [H _];exact H]. }
 destruct (CsrIrq.synchronous (fst(s j))) eqn:Q.
 - split.
   + intros [M W]. split;[split;[exact M|discriminate]|intros _ Z;discriminate].
   + intros [[M _] W]. exact (conj M Logic.I).
 - assert (T:LdEnable.trap (fst(s j))=false) by (unfold LdEnable.trap;now rewrite I,Q).
   assert (Y:PipelineIrqAdmits.request (fst(s j))=false ->
      PipelineAccess.allowed env s j ->
      (PipelineWalkReport.report env s j <-> PipelineTranslation.records env s j)).
   { intros M U. exact (PipelineTranslation.exact _ _ _ _ L E N T
       (proj1 (PipelineIrqAdmits.exact _) (proj2 (PipelineIrqAdmits.ordinary _ _ _ _ _ L E I) M)) U). }
   split.
   + intros (M&U&W). exact (conj (conj M (fun _=>U)) (fun _ _=>proj2 (Y M U) W)).
   + intros [[M H] W]. exact (conj M (conj (H eq_refl) (proj1 (Y M (H eq_refl)) (W eq_refl eq_refl)))).
Qed.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineFenceDecode
 HumaDutPipelineSfenceDecode HumaDutPipelineReturnBank HumaDutPipelineSystemDecode
 HumaDutPipelineSeipRoute HumaDutFenceNextDenied HumaDutStqFastTypeStore
 HumaDutNpcDeepVector HumaDutPipelineBranch HumaDutRobFlags.
Definition bank_result (env:nat->State) (s:nat->IFF) j:=
 let i:=Slots.slot (env(S j)) in
 if CsrPathRequest.candidate (GprOriginMatch.insn (GprOrigin.source s j i))
 then csr_result env s j else PipelineEventBefore.terminal (env j) (fst(s j)) i.
Lemma regular_noncsr env s j:PipelineRegular.decode env s j ->
 CsrPathRequest.candidate (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))))=false.
Proof.
 intros [A|[[B _]|[S0|D]]];apply PipelineSeipRoute.opcode.
 - unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in A. intuition congruence.
 - unfold NpcDeepVector.legal in B. intuition congruence.
 - rewrite (StqFastTypeStore.store_opcode _ S0). discriminate.
 - rewrite (StqFastTypeStore.load_opcode _ D). discriminate.
Qed.
From Huma Require Import HumaDutPipelineTrapBackReduced.
From Huma Require Import HumaDutStatusBits.
Definition return_gap (env:nat->State) (s:nat->IFF) j:=
 let old:=fst(s j) in let x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))) in
 let m:=Bus.word old 235490 in
 PipelineReturn.operation env s j /\ PipelineReturnPermit.normal env s j /\
 (PipelineReturnNext.epc old x mod PipelineReturnNext.quantum old<>0 \/
  (Z.testbit m 17=true /\ (x<>0x30200073 \/ StatusBits.field m 11 2<>3))).
Lemma return_clean env s j:PipelineReturn.operation env s j ->
 PipelineReturnPermit.normal env s j -> (~return_gap env s j <-> return_result env s j).
Proof.
 intros Q A. unfold return_gap,return_result,PipelineReturnNext.aligned,PipelineReturnBits.agrees.
 cbv zeta. set (old:=fst(s j)) in *. set (x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) in *. destruct (Z.eq_dec (PipelineReturnNext.epc old x mod PipelineReturnNext.quantum old) 0) as [P|P].
 - destruct (Z.testbit (Bus.word old 235490) 17) eqn:B;[|intuition discriminate].
   destruct (Z.eqb_spec x 0x30200073);destruct (Z.eq_dec (StatusBits.field (Bus.word old 235490) 11 2) 3);intuition congruence.
 - intuition.
Qed.
Lemma return_failure start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> return_gap env s j ->
 ~PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros L N Gap C. pose proof Gap as [Q [A _]].
 destruct (proj1 (PipelineReturn.checker _ _ _ _ L N Q) C) as (_&_&Ra&Rb&_).
 exact (proj2 (return_clean _ _ _ Q A) (conj Ra Rb) Gap).
Qed.
Theorem return_checks start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> PipelineReturn.operation env s j ->
 (PhysicalChecker.checked (fst(s(S j))) <->
  PipelineReturnPermit.normal env s j /\
  WalkMode.records (fst(s j)) (fst(s(S j))) (Slots.slot (env(S j))) /\
  Seip.stable (env j) (fst(s j)) /\ ~return_gap env s j).
Proof.
 intros L N Q. split.
 - intro C. destruct (proj1 (PipelineReturn.checker _ _ _ _ L N Q) C) as (A&W&_&_&S0).
   exact (conj A (conj W (conj S0 (fun G=>return_failure _ _ _ _ L N G C)))).
 - intros (A&W&S0&G). destruct (proj1 (return_clean _ _ _ Q A) G) as [Ra Rb].
   exact (proj2 (PipelineReturn.checker _ _ _ _ L N Q) (conj A (conj W (conj Ra (conj Rb S0))))).
Qed.
Definition agreement env s r:=~PipelineDiagnostics.conflict env s r /\
 (forall j,S j=r -> PipelineClosure.selected env s j -> retired_event env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
  PipelineRegular.operation env s j ->
   PipelineLoadPortFree.delivery env s j /\ at_risk env s j) /\
 (forall j,S j=r -> sync env s j ->
  PipelineTrapReduced.report env s j /\ PipelineTrapStepPage.report env s j) /\
 (forall j,S j=r -> PipelineReturn.operation env s j -> return_result env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
   LdEnable.trap (fst(s j))=false -> bank_result env s j).
From Huma Require Import HumaCsr HumaDutIrqSources HumaDutFtqPcRead HumaDutSeip.
Local Open Scope Z_scope.
Definition irq_error old:=
 let m:=IrqSources.mg old in let s:=IrqSources.sg old in
 if HumaCsr.any m then HumaCsr.ex m && (HumaCsr.sw m || HumaCsr.ti m)
 else PipelineIrqAdmits.request old || (negb (HumaCsr.ex s) && HumaCsr.sw s && HumaCsr.ti s).
Definition event_fields (env:nat->State) (s:nat->IFF) j:=
 let old:=fst(s j) in
 if CsrIrq.taken old then
   PipelineEventBefore.irq_vector old mod 4<2 /\ FtqPcRead.pc old mod 2=0 /\ Seip.stable (env j) old
 else if CsrIrq.synchronous old then True
 else PipelineAccess.allowed env s j /\ PipelineTranslation.records env s j.
Lemma event_fields_exact start env s j:DutTrace.legal start env s (S j) ->
 PipelineClosure.selected env s j ->
 (retired_event env s j <-> irq_error (fst(s j))=false /\ event_fields env s j).
Proof.
 intros L E. unfold retired_event,event_fields,irq_error;cbv zeta.
 set (old:=fst(s j)) in *.
 pose proof (proj1 (IrqExact.samples _ _ _ _ _ L E)) as I. fold old in I.
 destruct (CsrIrq.taken old) eqn:T.
 - unfold PipelineEventBefore.interrupt,IrqSources.domain,HumaCsr.irq_domain.
   rewrite PipelineIrqAdmits.trigger.
   destruct (HumaCsr.any (IrqSources.mg old));[rewrite negb_true_iff;tauto|].
   destruct (PipelineIrqAdmits.request old),(HumaCsr.ex (IrqSources.sg old)),
     (HumaCsr.sw (IrqSources.sg old)),(HumaCsr.ti (IrqSources.sg old));cbn [negb orb andb];intuition discriminate.
 - symmetry in I. unfold IrqWinner.incoming in I. apply orb_false_iff in I as [M U].
   unfold HumaCsr.any in U. rewrite !orb_false_iff in U. destruct U as [[A B] C].
   now rewrite M,A,B,C,orb_false_r.
Qed.
Definition other_checks env s r:=~PipelineDiagnostics.conflict env s r /\
 (forall j,S j=r -> PipelineClosure.selected env s j -> retired_event env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
  PipelineRegular.operation env s j ->
   PipelineLoadPortFree.delivery env s j /\ at_risk env s j) /\
 (forall j,S j=r -> sync env s j ->
  PipelineTrapReduced.report env s j /\ PipelineTrapStepPage.report env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
   LdEnable.trap (fst(s j))=false -> bank_result env s j).
Lemma synchronous start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> sync env s j ->
 (DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)) /\ PhysicalChecker.checked (fst(s(S j))) <->
  (PipelineTrapCheck.control env s j /\ PipelineTrapCheck.fields env s j (Slots.slot (env(S j)))) /\
  WalkMode.records (fst(s j)) (fst(s(S j))) (Slots.slot (env(S j)))).
Proof.
 intros L N (E&I&S0).
 apply (PipelineTrapWalk.synchronous _ _ _ _ L N E I S0).
 intro C. apply (PipelineWalkContract.reverse _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)).
 intros n H. exact (PipelineStable.checker_port _ n C ltac:(lia)).
Qed.
Lemma barrier start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> PipelineFenceExact.operation env s j ->
 (PhysicalChecker.checked (fst(s(S j))) <-> PipelineFenceExact.agreement env s j).
Proof. intros L N (E&T&Op&Key). exact (PipelineFenceExact.checker _ _ _ _ L E N T Op Key). Qed.
Theorem joint_split start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  ((forall j,(j<k)%nat -> ~return_gap env s j) /\ (forall r,(r<=k)%nat -> other_checks env s r))).
Proof.
 intros L N.
 assert (P:forall r,(r<=k)%nat -> StqFastTypeQNoA.rv32im s r) by (intros r R a b T;apply N;lia).
 pose proof (proj2 (proj2 (proj2 (reduce _ _ _ _ L N)))) as B.
 split.
 - intro Y. split.
   { intros j J Bad. pose proof Bad as [Q [A _]].
     destruct (proj1 (PipelineReturn.checker _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L J)
       (P j ltac:(lia)) Q) (proj1 (proj1 B Y (S j) J))) as (_&_&Ra&Rb&_).
     exact (proj2 (return_clean _ _ _ Q A) (conj Ra Rb) Bad). }
   intros r R. destruct (proj1 B Y r R) as [C G]. split;[exact G|].
   split.
   { intros j J E. subst r. pose proof (WbRobRetained.prefix _ _ _ _ _ L R) as V.
     pose proof (event_check _ _ _ _ V E C) as Event.
     apply (proj2 (retired_event_exact _ _ _ _ V (P _ R) E)).
     split;[exact (project_events _ _ _ _ V (P _ R) E Event)|]. intros I _.
     exact (PipelineWalkReport.necessary _ _ _ _ V E (P j ltac:(lia)) (event_arb _ _ _ _ V E Event) I C). }
   split.
   { intros j J E D. subst r. pose proof (WbRobRetained.prefix _ _ _ _ _ L R) as V.
     destruct (proj2 (proj1 (proj1 (regular _ _ _ _ V (P _ R) E (event_check _ _ _ _ V E C) D) C))) as [Del Use]. exact (conj Del (fun _ _ _ _ _ _ _ _ _ _=>Use)). }
   split.
   2:{ intros j J E T. subst r.
         pose proof (WbRobRetained.prefix _ _ _ _ _ L R) as V.
         pose proof (P j ltac:(lia)) as Nj.
         unfold bank_result;cbv zeta.
         destruct (CsrPathRequest.candidate _) eqn:K.
         + pose proof (csr_operation_exact _ _ _ _ V (conj E (conj T K))) as O.
           destruct (proj1 (PipelineZicsrRetire.checker _ _ _ _ V Nj O) C) as (Permit&U&W&_).
           exact (proj1 (csr_report _ _ _ _ V Nj O Permit) (conj U W)).
         + pose proof (event_check _ _ _ _ V E C) as Ev.
           pose proof (project_events _ _ _ _ V (P _ R) E Ev) as A.
           unfold event_result in A;cbv zeta in A. unfold LdEnable.trap in T.
           pose proof (proj1 (orb_false_iff _ _) T) as H. destruct H as [I Y0].
           rewrite I in A. destruct (proj2 A Y0) as [_ Options].
           assert (Reg:PipelineRegular.decode env s j ->
               PipelineEventBefore.terminal (env j) (fst(s j)) (Slots.slot (env(S j)))).
           { intro D. exact (proj1 (proj1 (proj1 (regular _ _ _ _ V (P _ R) E Ev (conj T D)) C))). }
           destruct Options as [D|[[D _]|[[D _]|[[D _]|[[Z _]|[Q|[[Sf _]|[[Rt _]|[W _]]]]]]]]].
           * exact (Reg (or_introl D)).
           * exact (Reg (or_intror (or_introl D))).
           * exact (Reg (or_intror (or_intror (or_introl D)))).
           * exact (Reg (or_intror (or_intror (or_intror D)))).
           * congruence.
           * intros _. exact (proj2 (proj2 (proj2 (proj1 (barrier _ _ _ _ V Nj (conj E (conj T Q))) C)))).
           * intros _. exact (proj2 (proj2 (proj1 (PipelineSfence.checker _ _ _ _ V Nj (conj E (conj T Sf))) C))).
           * intros _. exact (proj2 (proj2 (proj2 (proj2 (proj1 (PipelineReturn.checker _ _ _ _ V Nj (conj E (conj T Rt))) C))))).
           * exact (proj1 (PipelineEventBefore.required _ _ _ _ V E)
               (proj2 (proj2 (proj1 (PipelineWait.checker _ _ _ _ V Nj (conj E (conj T W))) C)))). }
   intros j J Q. subst r.
   assert (U:DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0))).
   { specialize (Y j ltac:(lia)). unfold DutTrace.safe in Y.
     apply (proj1 (Forall_forall _ _) Y). apply nth_In. change (113<146)%nat. lia. }
   pose proof (WbRobRetained.prefix _ _ _ _ _ L R) as V.
   destruct (proj1 (synchronous _ _ _ _ V (P _ R) Q) (conj U C)) as [Hc W].
   assert (D:PipelineTrapBefore.report env s j).
   {
   apply (proj1 (PipelineTrapBefore.decision _ _ _ _ V (proj1 Q) (P j ltac:(lia)) (proj1 (proj2 Q)) (proj1 (event_check _ _ _ _ V (proj1 Q) C)) (proj2 (proj2 Q)))). apply (proj1 (PipelineTrapDecision.reduce _ _ _ _ V (proj1 Q) (proj1 (proj2 Q)) (proj2 (proj2 Q)) U)).
   exact Hc. }
   pose proof (proj1 (PipelineTrapReduced.exact _ _ _ _ V (proj1 Q) (proj1 (proj2 Q)) (proj2 (proj2 Q)) U) D) as Reduced. split;[exact Reduced|].
   pose proof (event_check _ _ _ _ V (proj1 Q) C) as Ev0.
   apply (proj1 (PipelineTrapStepPage.exact _ _ _ _ V (proj1 Q) (P j ltac:(lia)) (proj1 (proj2 Q)) (proj2 (proj2 Q)) U Reduced)).
   apply (proj1 (PipelineTrapRecords.exact _ _ _ _ V (proj1 Q) (P j ltac:(lia)) (proj1 (proj2 Q)) (proj1 Ev0) D)).
   exact (proj1 (PipelineWalkReport.exact _ _ _ _ V (proj1 Q) (P j ltac:(lia))
     (event_arb _ _ _ _ V (proj1 Q) Ev0) (proj1 (proj2 Q))) W).
 - intros [Ret Y]. apply (proj2 B). intros r R. destruct (Y r R) as [G [Ev [Ord [X Bank]]]]. split;[|exact G].
   pose proof (WbRobRetained.prefix _ _ _ _ r L R) as V.
   destruct r as [|j].
   { apply (via_path _ _ _ _ V). intros t J. discriminate. }
   destruct (Frame.at_edge _ _ _ _ V) as [d Hobs].
   destruct (ReadTrace.active_dec _ _ Hobs) as [Active|Idle].
   2:{ apply (via_path _ _ _ _ V). intros t J E. injection J as ->.
       exfalso. exact (Idle (proj2 (EdgeRetire.active_iff _ _ _ _ V) E)). }
   pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ V) Active) as E.
   destruct (proj1 (retired_event_exact _ _ _ _ V (P _ R) E) (Ev j eq_refl E)) as [Access Walk].
   pose proof (proj2 (PipelineDiagnostics.adapter _ _ _ _ (DutEdge.previous _ _ _ _ V)
       (P j ltac:(lia))) (proj1 (Y j ltac:(lia))) 113%nat (ltac:(unfold Safety.pending;lia))) as Guard.
   assert (Report:sync env s j -> PipelineTrapBefore.report env s j).
   { intro Q. exact (proj2 (PipelineTrapReduced.exact _ _ _ _ V E (proj1 (proj2 Q)) (proj2 (proj2 Q)) Guard)
          (proj1 (X j eq_refl Q))). }
   pose proof (restore_events _ _ _ _ V (P _ R) E Access Report) as Event.
   destruct (CsrIrq.taken (fst(s j))) eqn:Taken.
   { apply (proj2 (PipelineClosure.exact_step _ _ _ _ _ V E (PipelineClosure.interrupt env s j Taken))).
     intros [_ Gap]. exact (proj2 (proj2 Event) Taken Gap). }
   pose proof (event_arb _ _ _ _ V E Event) as Arb.
   pose proof (P j ltac:(lia)) as Nj.
   assert (Walked:PipelineWalkReport.report env s j).
   { destruct (CsrIrq.synchronous (fst(s j))) eqn:Z0;[|exact (Walk eq_refl eq_refl)].
     destruct (X j eq_refl (conj E (conj Taken Z0))) as [Reduced W0].
     pose proof (Report (conj E (conj Taken Z0))) as D.
     exact (proj2 (PipelineTrapRecords.exact _ _ _ _ V E Nj Taken (proj1 Event) D) (proj2 (PipelineTrapStepPage.exact _ _ _ _ V E Nj Taken Z0 Guard Reduced) W0)). }
   pose proof (proj2 (PipelineWalkReport.exact _ _ _ _ V E Nj Arb Taken) Walked) as W.
   destruct (CsrIrq.synchronous (fst(s j))) eqn:Sync.
   { assert (Q:sync env s j) by exact (conj E (conj Taken Sync)).
     pose proof Guard as U.
     apply (proj2 (proj2 (synchronous _ _ _ _ V (P _ R) Q)
       (conj (proj2 (PipelineTrapDecision.reduce _ _ _ _ V (proj1 Q) (proj1 (proj2 Q)) (proj2 (proj2 Q)) U)
          (proj2 (PipelineTrapBefore.decision _ _ _ _ V E Nj Taken (proj1 Event) Sync) (Report Q))) W))).
   }
   assert (T:LdEnable.trap (fst(s j))=false) by (unfold LdEnable.trap;now rewrite Taken,Sync).
   pose proof (proj2 (PipelineZicsrWalk.bridge _ _ _ _ V E Arb Taken) W) as Contract.
   unfold event_result in Access;cbv zeta in Access.
   rewrite Taken in Access.
   destruct (proj2 Access Sync) as [Ft Options].
   pose proof (proj1 Event) as M.
   pose proof (Bank j eq_refl E T) as Pin. unfold bank_result in Pin;cbv zeta in Pin.
   assert (Regular:PipelineRegular.decode env s j -> PhysicalChecker.checked (fst(s(S j)))).
   { intro D. rewrite (regular_noncsr _ _ _ D) in Pin. destruct (Ord j eq_refl E (conj T D)) as [Del Use]. exact (proj2 (regular _ _ _ _ V (P _ R) E Event (conj T D))
       (conj (conj Pin (conj Del (recover_consumers _ _ _ _ V (P _ R) E T Arb Use))) Walked)). }
   destruct Options as [Alg|[[B0 _]|[[S0 _]|[[D _]|[[K U]|[Q|[[Sf0 U]|[[R0 U]|[W0 U]]]]]]]]].
   + exact (Regular (or_introl Alg)).
   + exact (Regular (or_intror (or_introl B0))).
   + exact (Regular (or_intror (or_intror (or_introl S0)))).
   + exact (Regular (or_intror (or_intror (or_intror D)))).
   + rewrite K in Pin. pose proof (conj E (conj T K)) as Q.
     exact (proj2 (PipelineZicsrRetire.checker _ _ _ _ V Nj (csr_operation_exact _ _ _ _ V Q))
       (conj (conj M (conj Ft U)) (let z:=proj2 (csr_report _ _ _ _ V Nj (csr_operation_exact _ _ _ _ V Q) (conj M (conj Ft U))) Pin in conj (proj1 z) (conj (proj2 z)
          (proj1 (PipelineZicsrFetch.exact _ _ _ _ V E Nj T Arb K) Contract))))).
   + rewrite (PipelineSeipRoute.opcode (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) ltac:(rewrite (proj1 Q);discriminate)) in Pin.
     specialize (Pin (PipelineFenceBank.single _ _ _ _ V E (proj2 (PipelineFenceDecode.selected _ _ _ _ V E T (proj1 Q))))).
     exact (proj2 (barrier _ _ _ _ V Nj (conj E (conj T Q)))
       (conj M (conj Ft (conj (proj1 (PipelineFenceExact.walk _ _ _ _ V E Nj T (proj1 Q) (proj2 Q) Arb) Contract)
        Pin)))).
   + pose proof (conj E (conj T Sf0)) as Q.
     unfold CsrPathRequest.candidate in Pin. rewrite (FenceDenied.lower _ Sf0) in Pin.
     specialize (Pin (PipelineFenceBank.single _ _ _ _ V E (or_intror (or_intror
       (proj1 (PipelineSfenceDecode.kind _ _ _ _ V E T Sf0)))))).
     exact (proj2 (PipelineSfence.checker _ _ _ _ V Nj Q) (conj (conj M (conj Ft U)) (conj W Pin))).
   + pose proof (conj E (conj T R0)) as Q.
     set (x:=GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) in *.
     assert (NC:CsrPathRequest.candidate x=false) by (destruct R0 as [U0|U0];rewrite U0;reflexivity).
     rewrite NC in Pin.
     assert (G0:PipelineSystemGates.special x) by (unfold PipelineSystemGates.special;tauto).
     pose proof (proj1 (PipelineSystemDecode.kind _ _ _ _ V E T G0)) as Ty.
     change (RobFlags.kind (fst(s j)) (Slots.slot (env(S j)))=PipelineSystemGates.classify x) in Ty.
     assert (Ty0:RobFlags.kind (fst(s j)) (Slots.slot (env(S j)))=(if x=?0x30200073 then 14 else 15))
       by (rewrite Ty;destruct R0 as [U0|U0];rewrite U0;reflexivity).
     specialize (Pin (proj2 (proj2 (PipelineReturnBank.single _ _ _ _ V E Ty0)))).
     destruct (proj1 (return_clean _ _ _ Q (conj M (conj Ft U))) (Ret j R)) as [Ra Rb].
     exact (proj2 (PipelineReturn.checker _ _ _ _ V Nj Q) (conj (conj M (conj Ft U)) (conj W (conj Ra (conj Rb Pin))))).
   + pose proof (conj E (conj T W0)) as Q. rewrite W0 in Pin.
     exact (proj2 (PipelineWait.checker _ _ _ _ V Nj Q) (conj (conj M (conj Ft U)) (conj W (proj2 (PipelineEventBefore.required _ _ _ _ V E) Pin)))).
Qed.
From Huma Require Import HumaDutPipelineCrossLine.
Definition prior_error (env:nat->State) (s:nat->IFF) r:=
 PipelineCrossLine.conflict s r \/
 PipelineTrapTop.conflict env s r \/
 exists j,S j=r /\ (return_gap env s j \/
   (PipelineClosure.selected env s j /\ irq_error (fst(s j))=true)).
Definition prior_checks env s r:=~PipelineDiagnostics.line_conflict s r /\
 (forall j,S j=r -> PipelineClosure.selected env s j -> event_fields env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
  PipelineRegular.operation env s j ->
   PipelineLoadPortFree.delivery env s j /\ at_risk env s j) /\
 (forall j,S j=r -> sync env s j ->
  PipelineTrapReduced.report env s j /\ PipelineTrapStepPage.report env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
   LdEnable.trap (fst(s j))=false -> bank_result env s j).
Theorem joint_prior start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> ~prior_error env s r /\ prior_checks env s r)).
Proof.
 intros L N. rewrite (joint_split _ _ _ _ L N). split.
 - intros [Ret All] r R. destruct (All r R) as (D&Events&Rest).
   split.
   + intros [Line|[Bad|(j&J&[G|[E I]])]].
     * exact (D (or_introl Line)).
     * exact (D (or_intror (or_intror Bad))).
     * subst r. exact (Ret j R G).
     * subst r. pose proof (proj1 (proj1 (event_fields_exact _ _ _ _
         (WbRobRetained.prefix _ _ _ _ _ L R) E) (Events j eq_refl E))) as X. congruence.
   + split;[exact (fun X=>D (or_intror (or_introl X)))|].
     split;[|exact Rest]. intros j J E. subst r. exact (proj2 (proj1 (event_fields_exact _ _ _ _
         (WbRobRetained.prefix _ _ _ _ _ L R) E) (Events j eq_refl E))).
 - intro All. split.
   + intros j J G. apply (proj1 (All (S j) J)). right. right. exists j. auto.
   + intros r R. destruct (All r R) as (Gap&Adj&Ev&Rest).
     split;[intros [X|[X|X]];[exact (Gap (or_introl X))|exact (Adj X)|exact (Gap (or_intror (or_introl X)))]|].
     split;[|exact Rest]. intros j J E. subst r.
     apply (proj2 (event_fields_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R) E)).
     split;[|exact (Ev j eq_refl E)]. destruct (irq_error (fst(s j))) eqn:I;[|reflexivity].
     exfalso. apply Gap. right. right. exists j. auto.
Qed.
From Huma Require Import HumaDutPipelineLoadSplit.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmFault HumaDutPipelineCsrReadGap.
Definition load_error env s r:=exists j,S j=r /\ PipelineClosure.selected env s j /\
 PipelineRegular.operation env s j /\ PipelineLoadFinalSample.loading env s j /\
 PipelineLoadField.address env s j /\ (PipelineLoadSplit.gap env s j \/ PipelineLoadHeldMmGap.gap env s j).
From Huma Require Import HumaDutPipelineZicsrMasks.
From Huma Require Import HumaDutPipelineSeipTerminal HumaDutPipelineSeipRead HumaDutPipelineSeipSampleGap HumaDutPipelineMipSampleGap.
From Huma Require Import HumaDutPipelineFetchRoot.
From Huma Require Import HumaDutPipelineCsrWriteGap HumaDutPipelineReturnGap HumaDutPipelinePrivGap HumaDutPipelineCsrPrivilege HumaDutPipelineCsrKnown HumaDutPipelineFetchDirect HumaDutPipelineMemoryGap HumaDutPipelineEncodingGap HumaDutPipelineMajorRetired HumaDutPipelineBranchOdd HumaDutPipelineFetchClean HumaDutPipelineFetchPage HumaDutPipelineDataPacket HumaDutPipelinePacketTail HumaDutPipelineFetchAllTail HumaDutPipelineSyncPacket.
From Huma Require Import HumaDutPipelineCsrPinGap.
Definition bank_gap env s j:=PipelineCsrPinGap.gap env s j \/ PipelineCsrWriteGap.gap env s j \/ PipelineCsrReadGap.gap env s j \/ PipelineMipSampleGap.gap env s j \/ PipelineSeipSampleGap.gap env s j \/ (PipelineSeipTerminal.ordinary env s j \/
 PipelineSeipRead.retained env s j \/ PipelineSeipRead.gap env s j).
Lemma bank_gap_exact env s j:bank_result env s j <-> ~bank_gap env s j.
Proof. exact (PipelineCsrPinGap.split_bank env s j). Qed.
Definition bank_error env s r:=exists j,S j=r /\ PipelineClosure.selected env s j /\
 LdEnable.trap (fst(s j))=false /\ bank_gap env s j.
From Huma Require Import HumaDutBus HumaDutCapture.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineBranchLow HumaDutPipelineBranchBefore
 HumaDutNpcDeepVector HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutCapture0 HumaDutSlotsBank0.
Lemma branch_decide x:PipelineBranch.supported x \/ ~PipelineBranch.supported x.
Proof.
 unfold PipelineBranch.supported,NpcDeepVector.legal,NpcDeepRob.valid.
 generalize (NpcDeepRaw.classify (x mod 128)) (LoadHistory.funct3 x) (x mod 128).
 intros. lia.
Qed.
From Huma Require Import HumaDutPipelineSeipTop.
Section Target.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition base32:=PipelineBranchOdd.base32 env s j.
Definition jump_gap:=LdEnable.trap old=false /\ PipelineBranch.supported x /\
 PipelineFetchReport.accepts old i=true /\ base32 /\ ~PipelineBranchLow.aligned env s j.
Definition vector_gap:=2<=PipelineEventBefore.irq_vector old mod 4.
Definition system_gap:=PipelineReturnGap.gap env s j \/ PipelinePrivGap.gap env s j \/ PipelineCsrPrivilege.gap env s j.
Lemma system_access start:DutTrace.legal start env s (S j) -> PipelineClosure.selected env s j ->
 StqFastTypeQNoA.rv32im s (S j) -> LdEnable.trap old=false -> ~PipelineIrqAdmits.missed old ->
 (PipelineAccess.allowed env s j <-> ~system_gap /\ PipelineCsrKnown.tail env s j).
Proof.
 intros L E N T M. unfold system_gap.
 rewrite (PipelineReturnGap.split_access _ _ _ _ L E N T M),
    (PipelinePrivGap.split_access _ _ _ _ L E N T M),
    (PipelineCsrKnown.split_access _ _ _ _ L E N T M). tauto.
Qed.
Definition routing_gap:=if CsrIrq.taken old then PipelineSeipTop.changed (env j) old \/ vector_gap \/ FtqPcRead.pc old mod 2<>0
 else jump_gap \/ (LdEnable.trap old=false /\ system_gap).
Definition routing_tail:=PipelineFetchDirect.tail env s j base32.
Lemma alignment_decide:PipelineBranchLow.aligned env s j \/ ~PipelineBranchLow.aligned env s j.
Proof.
 unfold PipelineBranchLow.aligned,PipelineBranchLow.compressed.
 destruct (103=?_);[lia|]. destruct (PipelineBranchBefore.jumps _ _ _),(_=?0);intuition lia.
Qed.
Lemma routing_tail_exact start:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 irq_error old=false -> (event_fields env s j <-> ~routing_gap /\ routing_tail).
Proof.
 intros L N E Q. unfold routing_tail. rewrite <-(PipelineFetchDirect.exact env s j base32).
 unfold event_fields,PipelineFetchDirect.raw,routing_gap,jump_gap,LdEnable.trap. cbv zeta. fold old i x.
 destruct (CsrIrq.taken old) eqn:I.
 { unfold vector_gap. rewrite <-PipelineSeipTop.stable.
   split.
   - intros (V&P&S). split;[intros [G|[B|O]];[exact (S G)|lia|exact (O P)]|constructor].
   - intros [No _]. split.
     + apply Z.nle_gt. intro B. exact (No (or_intror (or_introl B))).
     + split;[|exact (fun G=>No (or_introl G))].
       destruct (Z.eq_dec (FtqPcRead.pc old mod 2) 0);[assumption|exfalso;apply No;right;right;assumption]. }
 destruct (CsrIrq.synchronous old) eqn:S0.
 { split;[intro A;split;[|exact A]|intros [_ A];exact A].
   intros [[H _]|[H _]];discriminate. }
 assert (T:LdEnable.trap old=false) by (unfold LdEnable.trap;rewrite I,S0;reflexivity).
 assert (M:~PipelineIrqAdmits.missed old).
 { pose proof (proj1 (IrqExact.samples _ _ _ _ _ L E)) as J. fold old in J.
   rewrite I in J. symmetry in J. unfold IrqWinner.incoming in J.
   apply orb_false_iff in J as [A _]. unfold irq_error in Q. rewrite A in Q.
   intros [P _]. rewrite P in Q. discriminate. }
 assert (B:PipelineBranch.supported x -> (PipelineAccess.allowed env s j <->
    PipelineFetchReport.accepts old i=true /\ PipelineBranchLow.aligned env s j)).
 { intro D. exact (iff_trans (iff_sym (PipelineAccess.exact _ _ _ _ L E N T M))
     (PipelineAccess.branch _ _ _ _ L E N T M D)). }
 pose proof (system_access _ L E N T M) as X.
 split.
 - intros [A R]. split.
   + intros [(_&D&_&_&Z)|[_ G]];[exact (Z (proj2 (proj1 (B D) A)))|exact (proj1 (proj1 X A) G)].
   + split;[split;[intro D|intros _;exact (proj2 (proj1 X A))]|exact R].
     destruct (proj1 (B D) A) as [Y U]. exact (conj Y (fun _=>U)).
 - intros (No&[F G]&R). split;[|exact R].
   destruct (branch_decide x) as [D|D];[|exact (proj2 X (conj (fun W=>No (or_intror (conj eq_refl W))) (G D)))].
   destruct (F D) as [Y U]. apply (proj2 (B D)). split;[exact Y|].
   destruct alignment_decide as [A|A];[exact A|]. apply U. intro C.
   exact (No (or_introl (conj eq_refl (conj D (conj Y (conj C A)))))).
Qed.
Definition memory_gap:=routing_gap \/ PipelineMemoryGap.gap env s j.
Definition memory_tail:=PipelineMemoryGap.tail env s j base32.
Lemma memory_clear start:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 ~PipelineIrqAdmits.missed old -> CsrIrq.arbitration old (fst(s(S j))) ->
 ~PipelineMemoryGap.gap env s j.
Proof.
 intros L N E M A (T&[K|K]&D).
 - exact (D (proj1 (proj2 (proj1 (PipelineAccess.store _ _ _ _ L E N T M K) A)))).
 - exact (D (proj1 (proj2 (proj1 (PipelineAccess.load _ _ _ _ L E N T M K) A)))).
Qed.
Lemma memory_tail_exact start:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 irq_error old=false -> (event_fields env s j <-> ~memory_gap /\ memory_tail).
Proof.
 intros L N E Q. pose proof (routing_tail_exact _ L N E Q) as H.
 split.
 - intro F. destruct (proj1 H F) as [R A]. split.
   + intros [G|G];[exact (R G)|].
     pose proof (proj1 G) as T. change (LdEnable.trap old=false) in T.
     destruct (proj1 (orb_false_iff _ _) T) as [I Y].
     pose proof (proj2 (event_fields_exact _ _ _ _ L E) (conj Q F)) as D.
     unfold retired_event in D. cbv zeta in D. fold old in D. rewrite I,Y in D.
     assert (M:~PipelineIrqAdmits.missed old) by (intros [P _];rewrite (proj1 D) in P;discriminate).
     exact (memory_clear _ L N E M (proj2 (PipelineAccess.exact _ _ _ _ L E N T M)
       (proj1 (proj2 D))) G).
   + exact (PipelineMemoryGap.forward env s j base32 A).
 - intros [No A]. apply (proj2 H). split;[exact (fun G=>No (or_introl G))|].
   exact (PipelineMemoryGap.backward env s j base32 (fun G=>No (or_intror G)) A).
Qed.
Definition event_gap:=memory_gap \/ PipelineEncodingGap.gap env s j \/ PipelineMajorRetired.gap env s j \/ PipelineBranchOdd.gap env s j.
Definition event_tail:=PipelineFetchRoot.tail env s j.
Lemma event_tail_exact start:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 irq_error old=false -> (event_fields env s j <-> ~event_gap /\ event_tail).
Proof.
 intros L N E Q. unfold event_gap,event_tail.
 rewrite (memory_tail_exact _ L N E Q). unfold memory_tail.
 rewrite PipelineEncodingGap.exact,(PipelineMajorRetired.exact _ _ _ _ L E N (PipelineBranchOdd.base32 env s j)),PipelineBranchOdd.exact,(PipelineFetchClean.exact _ _ _ _ L E N),(PipelineFetchPage.regular _ _ _ _ L E (fun t m X=>N t m (Nat.lt_trans _ _ _ X (Nat.lt_succ_diag_r j)))),(PipelineDataPacket.regular _ _ _ _ L E),(PipelinePacketTail.regular _ _ _ _ L E N),(PipelineFetchAllTail.regular _ _ _ _ L E N),(PipelineFetchRoot.regular _ _ _ _ L E N). tauto.
Qed.
End Target.
Definition jump_error env s r:=exists j,S j=r /\ PipelineClosure.selected env s j /\ jump_gap env s j.
Theorem jump_failure start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> jump_error env s r ->
 ~PhysicalChecker.checked (fst(s r)).
Proof.
 intros L N (j&J&E&T&D&_&_&Bad) C. subst r.
 pose proof (proj1 (event_check _ _ _ _ L E C)) as M.
 pose proof (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
   (conj (PipelineStable.checker_port _ 25%nat C ltac:(lia))
         (PipelineStable.checker_port _ 26%nat C ltac:(lia)))) as A.
 exact (Bad (proj2 (proj1 (PipelineAccess.branch _ _ _ _ L E N T M D) A))).
Qed.
Definition event_error env s r:=exists j,S j=r /\ PipelineClosure.selected env s j /\ event_gap env s j.
Theorem event_failure start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> event_error env s r ->
 ~PhysicalChecker.checked (fst(s r)).
Proof.
 intros L N (j&J&E&G) C. subst r. destruct G as [[G|G]|[G|[G|G]]].
 5:exact (PipelineBranchOdd.unchecked _ _ _ _ L E N G C).
 4:exact (PipelineMajorRetired.unchecked _ _ _ _ L E N G C).
 3:exact (PipelineEncodingGap.unchecked _ _ _ _ L E N G C).
 2:{ exact (memory_clear _ _ _ _ L N E (proj1 (event_check _ _ _ _ L E C))
    (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
      (conj (PipelineStable.checker_port _ 25%nat C ltac:(lia))
            (PipelineStable.checker_port _ 26%nat C ltac:(lia)))) G). }
 unfold routing_gap in G.
 destruct (CsrIrq.taken (fst(s j))) eqn:T.
 - destruct (proj1 (PipelineEventBefore.irq _ _ _ _ L E T)
      (proj2 (proj2 (event_check _ _ _ _ L E C)) T)) as (_&V&P&S).
   unfold vector_gap in G. destruct G as [G|[B|O]];[exact (proj2 (PipelineSeipTop.stable _ _) S G)|lia|exact (O P)].
 - destruct G as [G|[_ [G|[G|G]]]].
   2:exact (PipelineReturnGap.unchecked _ _ _ _ L E N G C).
   2:exact (PipelinePrivGap.unchecked _ _ _ _ L E N G C).
   2:exact (PipelineCsrPrivilege.unchecked _ _ _ _ L E N G C).
   exact (jump_failure _ _ _ _ L N (ex_intro _ j (conj eq_refl (conj E G))) C).
Qed.
From Huma Require Import HumaDutPipelineIllegalGap HumaDutPipelineSyncGap.
Definition sync_error env s r:=exists j,S j=r /\ sync env s j /\ PipelineSyncGap.gap env s j.
Definition core_errors env s r:=event_error env s r \/ prior_error env s r \/ PipelineDiagnostics.line_conflict s r \/ load_error env s r \/ bank_error env s r \/ sync_error env s r.
From Huma Require Import HumaDutPipelineTrapDiag HumaDutPipelineTrapDiagMemory HumaDutPipelineLoadHeldMmExact HumaDutPipelineLoadHeldMmReduce HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmFlush.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldMmRace HumaDutPipelineLoadHeldMmCollision HumaDutPipelineLoadHeldMmAborted HumaDutPipelineLoadHeldMmReuse HumaDutPipelineLoadHeldMmRestart HumaDutPipelineLoadHeldMmEvicted HumaDutPipelineLoadHeldMmOrdered HumaDutPipelineLoadHeldMmLate HumaDutPipelineLoadHeldMmGapTime HumaDutPipelineLoadHeldMmOlder HumaDutPipelineSyncFetch HumaDutPipelineSyncPf.
From Huma Require Import HumaDutPipelineLoadHeldMmBusClosed.
Lemma device_fields_exact start env s j:DutTrace.legal start env s (S j) ->
 PipelineClosure.selected env s j -> StqFastTypeQNoA.rv32im s (S j) ->
 LdEnable.trap (fst(s j))=false -> PipelineLoadFinalSample.loading env s j ->
 (PipelineLoadSplit.device_checks env s j <-> ~PipelineLoadHeldMmGap.gap env s j /\ PipelineLoadHeldMmFlush.remaining env s j).
Proof.
 intros L E N T K.
 rewrite <-(PipelineLoadHeldMmFlush.exact _ _ _ _ L N), <-(PipelineLoadHeldMmOlder.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmGapTime.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmLate.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmOrdered.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmEvicted.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmRestart.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmReuse.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmAborted.exact _ _ _ _ L),
    <-(PipelineLoadHeldMmCollision.exact _ _ _ _ L E N T K),
    <-(PipelineLoadHeldMmRace.exact _ _ _ _ L N),
    <-(PipelineLoadHeldMmSame.exact _ _ _ _ L E N T K),
    <-PipelineLoadHeldMmGap.split_fields.
 exact (iff_trans (PipelineLoadHeldMmExact.exact _ _ _ _ L)
   (iff_trans (PipelineLoadHeldMmReduce.exact _ _ _ _ L E N T K)
              (PipelineLoadHeldMmUncFinal.exact _ _ _ _ L E N T K))).
Qed.
Definition checks_with_fetch env s r:=
 (forall j,S j=r -> PipelineClosure.selected env s j -> event_tail env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
  PipelineRegular.operation env s j ->
   at_risk env s j) /\
 (forall j,S j=r -> sync env s j ->
  PipelineFetchRoot.sync env s j).
Lemma source_address start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 PipelineRegular.operation env s j -> event_fields env s j -> irq_error (fst(s j))=false ->
 at_risk env s j -> PipelineLoadFinalSample.loading env s j ->
 CsrIrq.arbitration (fst(s j)) (fst(s(S j))) /\ PipelineLoadField.address env s j.
Proof.
 intros L N E [T _] F I Use K.
 pose proof (proj2 (event_fields_exact _ _ _ _ L E) (conj I F)) as R.
 pose proof (restore_events _ _ _ _ L N E (proj1 (proj1 (retired_event_exact _ _ _ _ L N E) R))
   ltac:(intros [_ [X Y]];unfold LdEnable.trap in T;rewrite X,Y in T;discriminate)) as Event.
 pose proof (event_arb _ _ _ _ L E Event) as A.
 pose proof (recover_consumers _ _ _ _ L N E T A Use) as C.
 exact (conj A (proj2 (PipelineLoadExtra.exact _ _ _ _ L E N T K A) (proj2 (proj2 (proj2 C)) K))).
Qed.
Lemma diag_guard start env s j:DutTrace.legal start env s j -> StqFastTypeQNoA.rv32im s j ->
 ~prior_error env s j -> ~PipelineDiagnostics.line_conflict s j ->
 DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)).
Proof.
 intros L N P A. refine (proj2 (PipelineDiagnostics.adapter _ _ _ _ L N) _ 113%nat ltac:(unfold Safety.pending;lia)).
 intros [X|[X|X]];[exact (P (or_introl X))|exact (A X)|exact (P (or_intror (or_introl X)))].
Qed.
Lemma sync_fields_exact start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> sync env s j ->
 DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)) ->
 (PipelineTrapReduced.report env s j <-> ~PipelineSyncGap.gap env s j /\ PipelineSyncGap.tail env s j).
Proof.
 intros L N (E&I&Y) G.
 exact (iff_trans (PipelineTrapDiag.equivalent _ _ _ _ L E I Y G)
   (iff_trans (PipelineTrapDiagMemory.equivalent _ _ _ _ L E N I)
     (iff_trans (PipelineIllegalGap.split_report _ _ _ _ L E I Y G)
       (PipelineSyncGap.split_fields env s j)))).
Qed.
From Huma Require Import HumaDutPipelineTrapPassive.
Theorem sync_failure start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s j -> sync env s j ->
 DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)) ->
 PipelineSyncGap.gap env s j -> ~PhysicalChecker.checked (fst(s(S j))).
Proof.
 intros L N Q G Bad C.
 refine (proj1 (proj1 (sync_fields_exact _ _ _ _ L N Q G) _) Bad).
 destruct Q as (E&I&Y).
 apply (proj1 (PipelineTrapReduced.exact _ _ _ _ L E I Y G)).
 apply (proj1 (PipelineTrapBefore.decision _ _ _ _ L E N I
    (proj1 (event_check _ _ _ _ L E C)) Y)).
 exact (proj1 (PipelineTrapDecision.reduce _ _ _ _ L E I Y G)
    (PipelineTrapPassive.necessary _ _ _ _ L E I Y G C)).
Qed.
Lemma sync_step_exact start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> sync env s j ->
 DutTrace.guarded (fst(s j)) (nth 113 assert_ports (0,0)) ->
 (PipelineTrapReduced.report env s j /\ PipelineTrapStepPage.report env s j <->
  ~PipelineSyncGap.gap env s j /\ PipelineFetchRoot.sync env s j).
Proof.
 intros L N0 Q G. assert (N:StqFastTypeQNoA.rv32im s j) by (intros a b X;apply N0;lia). rewrite (sync_fields_exact _ _ _ _ L N Q G).
 destruct Q as (E&I&Y). rewrite <-(PipelineFetchRoot.synchronous _ _ _ _ L E N0),<-(PipelineSyncPacket.exact _ _ _ _ L E N0 I Y G),<-(PipelineFetchAllTail.synchronous _ _ _ _ L E N0),<-(PipelinePacketTail.synchronous _ _ _ _ L E N0),<-(PipelineDataPacket.synchronous _ _ _ _ L E),<-(PipelineFetchPage.synchronous _ _ _ _ L E N),<-(PipelineSyncPf.exact _ _ _ _ L E N I Y),
   <-(PipelineSyncFetch.exact _ _ _ _ L E N I Y G). tauto.
Qed.
Lemma joint_with_fetch start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> ~core_errors env s r /\ checks_with_fetch env s r)).
Proof.
 intros L N. rewrite (joint_prior _ _ _ _ L N).
 assert (Bound:forall j,(j<k)%nat -> StqFastTypeQNoA.rv32im s (S j)) by (intros j J a b X;apply N;lia).
 assert (I:forall j,(j<k)%nat -> ~prior_error env s (S j) -> PipelineClosure.selected env s j ->
   irq_error (fst(s j))=false).
 { intros j J No E. destruct (irq_error _) eqn:X;[|reflexivity].
   exfalso. apply No. right;right. exists j. auto. }
 split;intros All r R.
 - destruct (All r R) as (No&Adj&Ev&Ord&Sync&Bank).
   assert (F:forall j,S j=r -> PipelineClosure.selected env s j -> PipelineRegular.operation env s j ->
      PipelineLoadFinalSample.loading env s j -> ~PipelineLoadSplit.gap env s j /\ PipelineLoadSplit.device_checks env s j).
   { intros j J E D K. subst r. destruct (Ord j eq_refl E D) as [Del Use].
     pose proof (WbRobRetained.prefix _ _ _ _ _ L R) as V.
     destruct (source_address _ _ _ _ V (Bound j R) E D (Ev j eq_refl E) (I j R No E) Use K) as [A Addr].
     apply (proj1 (PipelineLoadSplit.exact env s j)). destruct (Del K) as [U|U];[|exact U].
     apply (proj1 (PipelineLoadPortFree.combined _ _ _ _ V E (Bound j R) (proj1 D) A K Addr)).
     exact (PipelineLoadFinalSample.automatic _ _ _ _ V E ltac:(intros a b X;apply N;lia) (proj1 D) K U). }
   assert (SF:forall j,S j=r -> sync env s j ->
     ~PipelineSyncGap.gap env s j /\ PipelineFetchRoot.sync env s j).
   { intros j J S0. subst r.
     pose proof (diag_guard _ _ _ _ (WbRobRetained.prefix _ _ _ _ j L ltac:(lia))
       ltac:(intros a b T;apply N;lia) (proj1 (All j ltac:(lia))) (proj1 (proj2 (All j ltac:(lia))))) as Guard.
     exact (proj1 (sync_step_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
       ltac:(intros a b T;apply N;lia) S0 Guard) (Sync j eq_refl S0)). }
   split.
   + intros [(j&J&E&G)|[P|[P|[(j&J&E&D&K&_&G)|[(j&J&E&T&W)|(j&J&S0&G)]]]]].
     * subst r. exact (proj1 (proj1 (event_tail_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
         (Bound j R) E (I j R No E)) (Ev j eq_refl E)) G).
     * exact (No P).
     * exact (Adj P).
     * destruct G as [G|G];[exact (proj1 (F j J E D K) G)|].
       subst r. exact (proj1 (proj1 (device_fields_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
           E (Bound j R) (proj1 D) K) (proj2 (F j eq_refl E D K))) G).
     * exact (proj1 (bank_gap_exact _ _ _) (Bank j J E T) W).
     * exact (proj1 (SF j J S0) G).
   + assert (Tail:forall j,S j=r -> PipelineClosure.selected env s j -> event_tail env s j).
     { intros j J E. subst r. exact (proj2 (proj1 (event_tail_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
         (Bound j R) E (I j R No E)) (Ev j eq_refl E))). }
     refine (conj Tail (conj _ _)).
     2:{ intros j J S0. exact (proj2 (SF j J S0)). }
     intros j J E D. exact (proj2 (Ord j J E D)).
 - destruct (All r R) as (None&Tail&Ord&Sync).
   pose proof (fun X=>None (or_intror X)) as No.
   assert (Ev:forall j,S j=r -> PipelineClosure.selected env s j -> event_fields env s j).
   { intros j J E. subst r. apply (proj2 (event_tail_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
       (Bound j R) E (I j R (fun X=>No (or_introl X)) E))).
     split;[intro G;apply None;left;exists j;auto|exact (Tail j eq_refl E)]. }
   assert (P:~prior_error env s r) by (intro X;exact (No (or_introl X))).
   assert (Full:forall j,S j=r -> PipelineClosure.selected env s j ->
      LdEnable.trap (fst(s j))=false -> bank_result env s j).
   { intros j J E T. apply (proj2 (bank_gap_exact _ _ _)).
     intro W. apply No. right;right;right;left. exists j. auto. }
   refine (conj P (conj (fun X=>No (or_intror (or_introl X))) (conj Ev (conj _ (conj _ Full))))).
   2:{ intros j J S0. subst r. 
     pose proof (diag_guard _ _ _ _ (WbRobRetained.prefix _ _ _ _ j L ltac:(lia))
       ltac:(intros a b T;apply N;lia) (fun X=>proj1 (All j ltac:(lia)) (or_intror (or_introl X))) (fun X=>proj1 (All j ltac:(lia)) (or_intror (or_intror (or_introl X))))) as Guard.
     assert (Clear:~PipelineSyncGap.gap env s j).
     { intro G. apply No. right;right;right;right. exists j. auto. }
     exact (proj2 (sync_step_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
       ltac:(intros a b T;apply N;lia) S0 Guard) (conj Clear (Sync j eq_refl S0))). }
   intros j J E D. subst r. pose proof (Ord j eq_refl E D) as Use.
   split;[|exact Use]. intro K. right. apply (proj2 (PipelineLoadSplit.exact env s j)).
   assert (Clear:~(PipelineLoadSplit.gap env s j \/ PipelineLoadHeldMmGap.gap env s j)).
   { intro G. apply No. right;right;left. exists j.
     exact (conj eq_refl (conj E (conj D (conj K (conj (proj2 (source_address _ _ _ _
       (WbRobRetained.prefix _ _ _ _ _ L R) (Bound j R) E D (Ev j eq_refl E) (I j R P E) Use K)) G))))). }
   split;[exact (fun G=>Clear (or_introl G))|].
   exact (proj2 (device_fields_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
       E (Bound j R) (proj1 D) K) (conj (fun G=>Clear (or_intror G)) (PipelineLoadHeldMmBusClosed.remaining _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)))).
Qed.
From Huma Require Import HumaDutPipelineFetchGap HumaDutPipelineDataGap HumaDutPipelineDataRoot HumaDutPipelineTranslationTail.
Lemma translation_split start env s j:DutTrace.legal start env s (S j) -> StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j -> event_tail env s j <->
 ~(PipelineFetchGap.normal env s j \/ PipelineDataGap.gap env s j \/ PipelineDataRoot.gap env s j) /\ PipelineTranslationTail.data env s j.
Proof. intros L N E. unfold event_tail. rewrite PipelineFetchGap.regular,PipelineDataGap.regular,(PipelineDataRoot.regular _ _ _ _ L E).
 pose proof (PipelineTranslationTail.regular _ _ _ _ L E N). tauto. Qed.
From Huma Require Import HumaDutPipelineFaultRoot.
Lemma fault_split start env s j (L:DutTrace.legal start env s (S j))
 (N:StqFastTypeQNoA.rv32im s (S j)) (Q:sync env s j):
 PipelineFetchRoot.sync env s j <->
 ~(PipelineFetchGap.exception env s j \/ PipelineFaultRoot.gap env s j \/ PipelineTranslationTail.gap env s j).
Proof.
 destruct Q as (E&_&Y). rewrite PipelineFetchGap.synchronous,(PipelineFaultRoot.split_fault _ _ _ _ L E N Y),
  (PipelineTranslationTail.synchronous _ _ _ _ L E N Y). tauto.
Qed.
Definition translation_error env s r:=exists j,S j=r /\
 ((PipelineClosure.selected env s j /\ (PipelineFetchGap.normal env s j \/ PipelineDataGap.gap env s j \/ PipelineDataRoot.gap env s j)) \/
  (sync env s j /\ (PipelineFetchGap.exception env s j \/ PipelineFaultRoot.gap env s j \/ PipelineTranslationTail.gap env s j))).
Definition reproduced env s r:=core_errors env s r \/ translation_error env s r.
Definition remaining_checks env s r:=
 (forall j,S j=r -> PipelineClosure.selected env s j -> PipelineTranslationTail.data env s j) /\
 (forall j,S j=r -> PipelineClosure.selected env s j ->
  PipelineRegular.operation env s j ->
   at_risk env s j).
Lemma translation_errors_exact start env s r (L:DutTrace.legal start env s r) (N:StqFastTypeQNoA.rv32im s r):
 checks_with_fetch env s r <-> ~translation_error env s r /\ remaining_checks env s r.
Proof.
 split.
 - intros (A&B&C). split.
   + intros (j&J&[(E&G)|(Q&G)]).
     * exact (proj1 (proj1 (translation_split _ _ _ _ (eq_rect_r (DutTrace.legal start env s) L J) (eq_rect_r (StqFastTypeQNoA.rv32im s) N J) E) (A j J E)) G).
     * exact (proj1 (fault_split _ _ _ _ (eq_rect_r (DutTrace.legal start env s) L J) (eq_rect_r (StqFastTypeQNoA.rv32im s) N J) Q) (C j J Q) G).
   + split;[|exact B].
     * intros j J E. exact (proj2 (proj1 (translation_split _ _ _ _ (eq_rect_r (DutTrace.legal start env s) L J) (eq_rect_r (StqFastTypeQNoA.rv32im s) N J) E) (A j J E))).
 - intros (No&A&B). split;[|split;[exact B|]].
   + intros j J E. apply (proj2 (translation_split _ _ _ _ (eq_rect_r (DutTrace.legal start env s) L J) (eq_rect_r (StqFastTypeQNoA.rv32im s) N J) E)).
     split;[intro G;apply No;exists j;auto|exact (A j J E)].
   + intros j J Q. apply (proj2 (fault_split _ _ _ _ (eq_rect_r (DutTrace.legal start env s) L J) (eq_rect_r (StqFastTypeQNoA.rv32im s) N J) Q)).
     intro G. apply No. exists j;auto.
Qed.
Theorem joint_remaining start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> ~reproduced env s r /\ remaining_checks env s r)).
Proof.
 intros L N. rewrite (joint_with_fetch _ _ _ _ L N). unfold reproduced.
 split;intros All r R;specialize (All r R).
 - rewrite (translation_errors_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R) ltac:(intros x y B;apply N;lia)) in All. tauto.
 - rewrite (translation_errors_exact _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R) ltac:(intros x y B;apply N;lia)). tauto.
Qed.
Theorem except_reproduced start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k -> (forall r,(r<=k)%nat -> ~reproduced env s r) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> remaining_checks env s r)).
Proof.
 intros L N Ex. rewrite (joint_remaining _ _ _ _ L N). split.
 - intros All r R. exact (proj2 (All r R)).
 - intros All r R. exact (conj (Ex r R) (All r R)).
Qed.
Theorem joint start env s k:DutTrace.legal start env s k -> StqFastTypeQNoA.rv32im s k ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> agreement env s r)).
Proof.
 intros L N. pose proof (joint_split _ _ _ _ L N) as H. split.
 - intros Safe r R. destruct (proj2 (proj1 H Safe) r R) as (G&A&D&X&B).
   refine (conj G (conj A (conj D (conj X (conj _ B))))).
   intros j J Q. subst r.
   pose proof (proj2 (proj2 (proj2 (reduce _ _ _ _ L N)))) as Y.
   destruct (proj1 (PipelineReturn.checker _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros u v T;apply N;lia) Q) (proj1 (proj1 Y Safe (S j) R))) as (_&_&Ra&Rb&_).
   exact (conj Ra Rb).
 - intro G. apply (proj2 H). split.
   + intros j J Bad. pose proof Bad as [Q [A _]].
     destruct (G (S j) J) as (_&_&_&_&Ret&_).
     exact (proj2 (return_clean _ _ _ Q A) (Ret j eq_refl Q) Bad).
   + intros r R. destruct (G r R) as (D&A&C&X&_&B).
     exact (conj D (conj A (conj C (conj X B)))).
Qed.
Definition csr_checks env s r:=forall j,S j=r -> csr_operation env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in
 (PipelineZicsrRetire.ports s j <-> PipelineZicsrPermit.normal env s j /\ csr_result env s j) /\
 (PipelineZicsrEndpoints.simple env s j=true ->
   (PipelineZicsrRetire.ports s j <-> PipelineZicsrPermit.normal env s j /\ Seip.stable (env j) old)) /\
 (CsrIrq.arbitration old st ->
   (forall n,(17<=n<=26 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n) /\
   ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> PipelineZicsrPlain.bank env s j) /\
   ((forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n) <-> PipelineZicsrEndpoints.registers env s j)).
Theorem csr_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> csr_checks env s r.
Proof.
 intros L N j J E old st. subst r.
 assert (Nj:StqFastTypeQNoA.rv32im s j) by (intros a b H;apply N;lia).
 pose proof (csr_operation_exact _ _ _ _ L E) as O.
 pose proof (PipelineZicsrBefore.ports _ _ _ _ L Nj O) as Y.
 assert (R:PipelineZicsrRetire.ports s j <-> PipelineZicsrPermit.normal env s j /\ csr_result env s j).
 { rewrite Y. split;intros [B C];split;[exact B| |exact B|].
   - exact (proj1 (iff_trans (PipelineZicsrEndpoints.exact _ _ _ _ L Nj O B) (PipelineZicsrIdle.exact _ _ _ _ L Nj O B)) C).
   - exact (proj2 (iff_trans (PipelineZicsrEndpoints.exact _ _ _ _ L Nj O B) (PipelineZicsrIdle.exact _ _ _ _ L Nj O B)) C). }
 split;[exact R|].
 split.
 - intro D. rewrite Y. split;intros [B C];split;[exact B| |exact B|].
   + exact (proj1 (PipelineZicsrEndpoints.clean _ _ _ D) (proj1 (PipelineZicsrEndpoints.exact _ _ _ _ L Nj O B) C)).
   + exact (proj2 (PipelineZicsrEndpoints.exact _ _ _ _ L Nj O B) (proj2 (PipelineZicsrEndpoints.clean _ _ _ D) C)).
 - intro A. rewrite <-PipelineZicsrPlain.bank_exact,<-(PipelineZicsrEndpoints.read _ _ _ _ L Nj O A).
   exact (conj (PipelineZicsrRetire.controls _ _ _ _ L Nj O A)
     (conj (PipelineZicsrBefore.bank _ _ _ _ L Nj O A)
       (PipelineZicsrBefore.registers _ _ _ _ L Nj O A))).
Qed.

Definition bank_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 PipelineRegular.operation env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 (PipelineRegularBank.ports s j <-> PipelineRegularBank.conditions env s j) /\
 (forall n,(n<2)%nat -> PhysicalEvent.passes st n) /\
 (CsrIrq.arbitration old st ->
   ((forall n,(2<=n<=11)%nat -> PhysicalEvent.passes st n) <-> PipelineWalkReport.report env s j) /\
   (forall n,(12<=n<=16)%nat -> PhysicalEvent.passes st n) /\
   (forall n,(27<=n<=61)%nat ->
      (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i))) /\
   ((RobSpan.count old=S i -> PipelineSeipContinuous.held env j) ->
     forall n,(27<=n<=61)%nat -> PhysicalEvent.passes st n)).
Theorem bank_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> bank_checks env s r.
Proof.
 intros L N j J E [T D] old st i. subst r.
 split;[exact (PipelineRegularBank.exact _ _ _ _ L E N T D)|].
 split;[exact (PipelineRegularBank.parcels _ _ _ _ L E N)|]. intro A.
 exact (conj (PipelineRegularBank.walk _ _ _ _ L E N T A)
    (conj (PipelineRegularBank.fences _ _ _ _ L E N T D A)
     (conj (PipelineRegularBank.bank _ _ _ _ L E N T D A)
       (PipelineRegularBank.continuous _ _ _ _ L E N T D A)))).
Qed.

Definition regular_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 PipelineRegular.operation env s j ->
 (PipelineRegularBundle.ports s j <-> PipelineRegularBundle.conditions env s j) /\
 (~(PipelineRetirement.independent env s j=false /\ linked_crossing env s j) ->
  (PipelineRegularBundle.ports s j <->
   CsrIrq.arbitration (fst(s j)) (fst(s(S j))) /\ PipelineLoadPortFree.delivery env s j)).
Theorem regular_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> regular_checks env s r.
Proof.
 intros L N j J E [T D]. subst r.
 pose proof (PipelineRegularBundle.exact _ _ _ _ L E N T D) as Y.
 split;[exact Y|]. intro Quiet. rewrite Y. split.
 - intros [A O]. exact (conj A (proj1 (proj1 (aligned_outputs _ _ _ _ L N E T A) O))).
 - intros [A Del]. split;[exact A|]. apply (proj2 (aligned_outputs _ _ _ _ L N E T A)).
   split;[exact Del|]. apply (recover_consumers _ _ _ _ L N E T A).
   intros X C. contradiction (Quiet (conj X C)).
Qed.

Definition load_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 LdEnable.trap old=false ->
 LoadHistory.loads (LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j i)))=true ->
 (PipelineLoadBundle.ports s j <-> CsrIrq.arbitration old st /\
   (~PipelineLoadExtra.harmful env s j) /\
   PipelineLoadPortFree.returned env s j) /\
 (CsrIrq.arbitration old st ->
 (forall n,(17<=n<=26 \/ 62<=n<=68)%nat -> n<>19%nat -> PhysicalEvent.passes st n) /\
 (PipelineLoadFinalSample.uncontested env s j -> ~PipelineLoadExtra.harmful env s j ->
   PipelineLoadBundle.ports s j) /\
 (PipelineLoadBoundary.supplied env s j -> ~PipelineLoadExtra.harmful env s j ->
   PipelineLoadBundle.ports s j) /\
 (PhysicalEvent.passes st 19 <-> (~PipelineLoadExtra.harmful env s j)) /\
 (PhysicalEvent.passes st 69 <-> PipelineLoadFinalSample.writeback env s j)).
Theorem load_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> load_checks env s r.
Proof.
 intros L N j J E old st i T K. subst r.
 pose proof (PipelineLoadBundle.exact _ _ _ _ L E N T K) as Bundle.
 assert (Fields:CsrIrq.arbitration old st ->
   (PipelineLoadExact.fields env s j <-> (~PipelineLoadExtra.harmful env s j))).
 { intro A. rewrite (PipelineLoadField.fields _ _ _ _ L E ltac:(intros u v W;apply N;lia) T K).
   setoid_rewrite (PipelineLoadExtra.exact _ _ _ _ L E N T K A). reflexivity. }
 assert (Both:PipelineLoadBundle.ports s j <-> CsrIrq.arbitration old st /\
   (~PipelineLoadExtra.harmful env s j) /\
   PipelineLoadDeliveryExact.delivered env s j).
 { rewrite Bundle. split.
   - intros [A O]. destruct (proj2 (PipelineFiltered.load _ _ _ _ L E N T A K) O) as [P V].
     exact (conj A (conj (proj1 (Fields A) P)
       (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N T A K V))).
   - intros (A&P&D). split;[exact A|]. apply (proj1 (PipelineFiltered.load _ _ _ _ L E N T A K)).
     pose proof (proj2 (Fields A) P) as F. split;[exact F|].
     exact (PipelineLoadDeliveryExact.sufficient _ _ _ _ L E N T A K (proj1 F) D). }
 split.
 { rewrite Both. split;intros (A&P&D);split;[exact A| |exact A|];split;try exact P.
   - exact (proj1 (PipelineLoadPortFree.combined _ _ _ _ L E N T A K
       (proj1 (proj2 (Fields A) P))) D).
   - exact (proj2 (PipelineLoadPortFree.combined _ _ _ _ L E N T A K
       (proj1 (proj2 (Fields A) P))) D). }
 intro A.
 destruct (PipelineLoadLocal.checks _ _ _ _ L E N T
   (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) A K) as (_&_&_&Y&_&D).
 pose proof (PipelineLoadExtra.exact _ _ _ _ L E N T K A) as Addr.
 pose proof (PipelineLoadFinalSample.register _ _ _ _ L E N T A K) as Data.
 setoid_rewrite Addr in Y. rewrite Data in D.
 split;[exact (PipelineLoadBundle.controls _ _ _ _ L E N T K A)|].
 split.
 - intros Direct No. apply (proj2 Both). split;[exact A|]. split;[exact No|].
   exact (PipelineLoadFinalSample.automatic _ _ _ _ L E ltac:(intros u v W;apply N;lia) T K Direct).
 - split.
   + intros S0 No. apply (proj2 Both). split;[exact A|]. split;[exact No|].
     apply (proj2 (PipelineLoadFinalSample.combined _ _ _ _ L E N T A K
       (proj1 (proj2 (Fields A) No)))).
     exact (PipelineLoadFinalSample.from_supply _ _ _ _ L E N T A (proj1 (proj2 (Fields A) No)) K S0).
   + split;[|exact D]. split.
     * intros P Bad. pose proof (PipelineLoadFieldOperand.original _ _ _ (PipelineLoadExtra.changed _ _ _ Bad)) as W.
       exact (proj1 Y P (PipelineConsumer.load _ _ _ K W) W Bad).
     * intro H. exact (proj2 Y (fun _ _=>H)).
Qed.

From Huma Require Import HumaDutPipelineZicsrHistory.
Theorem data_failure start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> (load_error env s r \/ bank_error env s r) ->
 ~PhysicalChecker.checked (fst(s r)).
Proof.
 intros L N [(j&J&E&D&K&_&[G|G])|(j&J&E&T&[H|[H|[H|[H|[H|[O|G]]]]]])] Check;subst r.
 - pose proof (proj1 (load_checks_verified _ _ _ _ L N j eq_refl E (proj1 D) K)) as Ports.
   assert (All:PipelineLoadBundle.ports s j).
   { intros n H. exact (PipelineStable.checker_port _ n Check ltac:(lia)). }
   exact (proj1 (proj1 (PipelineLoadSplit.exact env s j) (proj2 (proj2 (proj1 Ports All)))) G).
 - exact (PipelineLoadHeldMmFault.failed _ _ _ _ L E N (proj1 D) K G Check).
 - exact (PipelineCsrPinGap.failed _ _ _ _ L ltac:(intros a b U;apply N;lia) (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 H)))) H Check).
 - exact (PipelineCsrWriteGap.failed _ _ _ _ L ltac:(intros a b U;apply N;lia) (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 H)))) H Check).
 - exact (PipelineCsrReadGap.failed _ _ _ _ L ltac:(intros a b U;apply N;lia) (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 H)))) H Check).
 - exact (PipelineMipSampleGap.failed _ _ _ _ L ltac:(intros a b U;apply N;lia) (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 H)))) H Check).
 - exact (PipelineSeipSampleGap.failed _ _ _ _ L ltac:(intros a b U;apply N;lia) (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 H)))) H Check).
 - exact (proj2 (proj2 (PipelineSeipTerminal.failed _ _ _ _ L E ltac:(intros a b U;apply N;lia) O)) Check).
 - assert (D:CsrPathRequest.candidate (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))))=true /\ CsrPathRequest.write (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j)))))=false).
   { destruct G as [(C&W&_)|(C&W&_)];exact (conj C W). }
   exact (proj1 (proj2 (proj1 (PipelineSeipRead.checker _ _ _ _ L ltac:(intros a b U;apply N;lia)
     (csr_operation_exact _ _ _ _ L (conj E (conj T (proj1 D)))) (proj2 D)) Check)) G).
Qed.
Definition branch_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 PipelineBranch.supported (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) ->
 PipelineBranchDelta.checks env s j.
Theorem branch_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> branch_checks env s r.
Proof. intros L N j J E T B. subst r. exact (PipelineBranchDelta.individual _ _ _ _ L E N T B). Qed.
Definition integer_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 LdEnable.trap old=false -> GprPositiveLookup.encoding (GprOriginMatch.insn (GprOrigin.source s j i)) ->
 (PipelineIntegerBundle.ports s j <-> ~PipelineIrqAdmits.missed old /\
   PipelineFetchReport.accepts old i=true /\ PipelineIntegerMultiply.check env s j) /\
 (CsrIrq.arbitration old st ->
   (forall n,(17<=n<=26 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n) /\
   (PhysicalEvent.passes st 69 <-> PipelineIntegerMultiply.check env s j) /\
   ((~PipelineIntegerConstant.fixed env s j -> PipelineIntegerCross.active env s j ->
     PipelineDirect.free s j i (GprOriginMatch.insn (GprOrigin.source s j i))) ->
     PipelineIntegerWalk.writeback env s j)).
Theorem integer_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> integer_checks env s r.
Proof.
 intros L N j J E old st i T K. subst r.
 assert (Value: CsrIrq.arbitration old st ->
   (PhysicalEvent.passes st 69 <-> PipelineIntegerMultiply.check env s j)).
 { intro A.
 rewrite <- (iff_trans (PipelineIntegerConstant.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerDelta.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerCross.exact _ _ _ _ L E N) (iff_trans (PipelineIntegerMonotone.exact _ _ _ _ L E N K T A) (PipelineIntegerMultiply.exact _ _ _ _ L E N K T A))))).
 unfold st. rewrite (PipelineIntegerBundle.value _ _ _ _ L E N K T A).
 pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
 pose proof (PipelineFiltered.integer_exact _ _ _ _ L E N T I A
   (PipelineIntegerBundle.quiet _ _ _ _ L E N K T) K) as B.
 split.
 - intros W C. exact (proj1 B (fun _ _=>W)
    (PipelineConsumer.arithmetic _ _ _ _ L N
      (PipelineDualWitness.refine_collision _ _ _ _ L E N C)) C).
 - intro H. destruct (PipelineDualWitness.decide s j i) as [C|C].
   + destruct (PipelineRetirement.independent env s j) eqn:Z.
     * exact (PipelineIntegerBundle.writeback _ _ _ _ L E N K T A (fun _=>Z)).
     * exact (proj2 B (fun _=>H) C Z).
   + exact (PipelineIntegerBundle.writeback _ _ _ _ L E N K T A (fun D=>False_rect _ (C D))).
 }
 split.
 - split.
   + intro P. destruct (proj1 (PipelineIntegerBundle.exact _ _ _ _ L E N K T) P) as (M&V&_).
     pose proof (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
       (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia)))) as A.
     exact (conj M (conj V (proj1 (Value A) (P 69%nat ltac:(lia))))).
   + intros (M&V&H). pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
     pose proof (PipelineIntegerBundle.quiet _ _ _ _ L E N K T) as F.
     assert (A:CsrIrq.arbitration old st).
     { apply (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)). split.
       - exact (proj2 (PipelineFetchReport.integer25 _ _ _ _ L E
           ltac:(intros a b U;apply N;lia) F I K) V).
       - exact (proj2 (proj2 (PipelineTrapEvent.pair _ _ _ _ L E))
           (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)). }
     apply (proj2 (PipelineIntegerBundle.exact _ _ _ _ L E N K T)).
     exact (conj M (conj V (proj2 (PipelineFiltered.integer_exact _ _ _ _ L E N T I A F K)
        (fun _=>proj2 (iff_trans (PipelineIntegerConstant.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerDelta.exact _ _ _ _ L E N K T A) (iff_trans (PipelineIntegerCross.exact _ _ _ _ L E N) (iff_trans (PipelineIntegerMonotone.exact _ _ _ _ L E N K T A) (PipelineIntegerMultiply.exact _ _ _ _ L E N K T A))))) H)))).
 - intro A. exact (conj (PipelineIntegerBundle.controls _ _ _ _ L E N K T A)
    (conj (Value A) (fun Free=>proj1 (PipelineIntegerBundle.value _ _ _ _ L E N K T A)
      (proj2 (Value A) (fun NF C D=>False_rect _ (D (Free NF C))))))).
Qed.
Definition store_checks env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn
   (GprOrigin.source s j (Slots.slot (env(S j))))))=true ->
 PipelineStoreControl.controls env s j /\
 PipelineStoreExtra.checks env s j.
Theorem store_checks_verified start env s r:DutTrace.legal start env s r ->
 StqFastTypeQNoA.rv32im s r -> store_checks env s r.
Proof.
 intros L N j J E T K. subst r.
 exact (conj (PipelineStoreControl.retired _ _ _ _ L E N T K)
   (PipelineStoreExtra.individual _ _ _ _ L E N T K)).
Qed.

Definition store_outputs env s r:=forall j,S j=r -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false ->
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn
   (GprOrigin.source s j (Slots.slot (env(S j))))))=true ->
 PipelineStoreReport.lanes env s j /\ PipelineStoreLocal.retired_lanes env s j.
Theorem stores start env s r:DutTrace.legal start env s r -> StqFastTypeQNoA.rv32im s r ->
 agreement env s r -> store_outputs env s r.
Proof.
 intros L N (_&Events&Ord&_) j J E T K. subst r.
 pose proof (restore_events _ _ _ _ L N E (proj1 (proj1 (retired_event_exact _ _ _ _ L N E) (Events j eq_refl E))) ltac:(intros [_ [I S0]];unfold LdEnable.trap in T;rewrite I,S0 in T;discriminate)) as Event.
 assert (D:PipelineRegular.operation env s j)
   by exact (conj T (or_intror (or_intror (or_introl K)))).
 pose proof (event_arb _ _ _ _ L E Event) as Arb.
 destruct (proj2 (PipelineStoreExtra.individual _ _ _ _ L E N T K) Arb)
    as (_&_&_&_&_&Lanes).
 pose proof (recover_consumers _ _ _ _ L N E T Arb (proj2 (Ord j eq_refl E D))) as Consumers.
 destruct (proj1 (proj2 (proj2 Consumers)) K) as [Address Data].
 exact (Lanes Address Data).
Qed.
From Huma Require Import HumaDutPipelineDrobLoadCross HumaDutPipelineStoreWalkVpn
 HumaDutPipelineStoreWalkVa HumaDutNpcDeepLdIqNetworks HumaDutStqDataVersion HumaDutArbReplay HumaDutStqStaMode.
(* A local, observable PRF discrepancy. This predicate contains no checker
   output, ISA assertion, or condition on the result of the consumer. *)
Definition deferred_read (env:nat->State) (s:nat->IFF) j:=
 let i:=Slots.slot (env(S j)) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 exists b t h z k d,let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 PipelineConsumer.source env s j t (snd v) k /\ snd v<>0 /\
 (S k<j /\ h<k /\ z<18 /\ 17<=PipelineWakeFind.stamp h z)%nat /\
 PipelineWakeFind.pulse s t (snd v) h d z /\
 PipelineIntegerWbCross.changed s (PipelineWakeFind.stamp h z) k (fst v) d (snd v) /\
 PipelineRecentPair.pair s v=true /\
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)<>StqDataVersion.fetch s v.
Lemma read_observed start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 linked_crossing env s j -> deferred_read env s j.
Proof.
 intros L N E (b&t&h&z&k&d&a&q&R&NZ&[J [H [Z [T [P _]]]]]&Y&C&_).
 exists b,t,h,z,k,d. cbv zeta.
 split;[exact R|]. split;[exact NZ|]. split;[lia|]. split;[exact Y|].
 rewrite <-T in C. split;[exact C|]. split.
 - exact (PipelineRecentPair.needed _ _ _ _ L E N t d h z k b R ltac:(lia) Y C).
 - unfold StqDataVersion.fetch. rewrite (proj2 (Z.eqb_neq _ _) NZ).
   destruct C as (_&_&u&w&_&_&_&A&B&Diff). rewrite A,B. exact Diff.
Qed.
Definition vpn_read env s j:=
 let i:=Slots.slot (env(S j)) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 (StqProtocol.stores (LoadHistory.key x)=true /\ PipelineStoreWalkVa.risk env s j) \/
 (LoadHistory.loads (LoadHistory.key x)=true /\ PipelineDrobLoadCross.actual env s j).
Lemma vpn_observed start env s j:DutTrace.legal start env s (S j) ->
 StqFastTypeQNoA.rv32im s (S j) -> PipelineClosure.selected env s j ->
 LdEnable.trap (fst(s j))=false -> PipelineTranslationTail.risk env s j ->
 linked_crossing env s j /\ vpn_read env s j.
Proof.
 intros L N E T [[K R]|[K R]].
 - split.
   + apply (link_crossing _ _ _ _ L N E).
     destruct R as [(t&b&m&p&B&M&V&_&h&d&z&[U [Z _]]&Y&C&D) _].
     exists false,t,h,z,m,d. split;[exact (PipelineConsumer.address env s j (S t) b m p K B V M)|].
     split;[exact (proj2 (proj1 M))|]. split;[intro F;exact (Z.lt_neq _ _ (proj1 V) (eq_sym F))|].
     exact (conj (conj U Z) (conj Y (conj C D))).
   + left. exact (conj K (proj2 (PipelineStoreWalkVpn.exact _ _ _ _ L E N K) R)).
 - destruct (PipelineDrobLoadCross.evidence _ _ _ _ L E N T K R) as [C A].
   exact (conj (link_crossing _ _ _ _ L N E C) (or_intror (conj K A))).
Qed.
Definition exposed_consumer env s j:=
 PipelineRegular.operation env s j /\ PipelineRetirement.independent env s j=false /\
 PipelineRecentPair.alarm env s j=true /\ PipelineRecentBranch.closed env s j=false /\
 PipelineRecentMemory.closed env s j=false /\ PipelineRecentInteger.closed env s j=false /\
 PipelineImmSaturated.closed env s j=false /\ PipelineRegSaturated.closed env s j=false /\
 PipelineBranchSaturated.closed env s j=false /\ PipelineMemoryRisk.closed env s j=false.
Definition prf_mismatch env s r:=exists j,S j=r /\ PipelineClosure.selected env s j /\
 linked_crossing env s j /\ deferred_read env s j /\
 ((LdEnable.trap (fst(s j))=false /\ StqStaMode.direct (fst(s j))=false /\ vpn_read env s j)
  \/ exposed_consumer env s j).
Lemma after_prf start env s r:DutTrace.legal start env s r -> StqFastTypeQNoA.rv32im s r ->
 ~prf_mismatch env s r -> remaining_checks env s r.
Proof.
 intros L N No. split.
 - intros j <- E T D R. destruct (vpn_observed _ _ _ _ L N E T R) as [X V].
   exfalso. apply No. exists j. exact (conj eq_refl (conj E (conj X
     (conj (read_observed _ _ _ _ L N E X) (or_introl (conj T (conj D V))))))).
 - intros j <- E Op B X A Br M I Imm Reg J Mem. exfalso. apply No. exists j.
   split;[reflexivity|]. split;[exact E|]. split;[exact X|]. split;[exact (read_observed _ _ _ _ L N E X)|].
   right. unfold exposed_consumer. exact (conj Op (conj B (conj A (conj Br (conj M
     (conj I (conj Imm (conj Reg (conj J Mem))))))))).
Qed.
Theorem except_deferred_read start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k -> (forall r,(r<=k)%nat -> ~prf_mismatch env s r) ->
 ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
  (forall r,(r<=k)%nat -> ~reproduced env s r)).
Proof.
 intros L N No. rewrite (joint_remaining _ _ _ _ L N).
 split;intros H r R;specialize (H r R);
 pose proof (after_prf _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R)
   ltac:(intros a b T;apply N;lia) (No r R));tauto.
Qed.
Definition mismatch env s r:=reproduced env s r \/ prf_mismatch env s r.
Theorem all_checks start env s k:DutTrace.legal start env s k ->
 StqFastTypeQNoA.rv32im s k ->
 (forall r,(r<=k)%nat -> ~mismatch env s r) ->
 forall r,(r<=k)%nat -> DutTrace.safe (fst(s r)).
Proof.
 intros L N M. apply (proj2 (except_deferred_read _ _ _ _ L N
   (fun r R P=>M r R (or_intror P)))).
 intros r R P. exact (M r R (or_introl P)).
Qed.
Theorem execution start env:exists s,forall k,
 (DutEnvironment.admissible start env k <-> DutTrace.legal start env s k) /\
 (forall other,DutTrace.legal start env other k -> forall j,(j<=k)%nat -> other j=s j) /\
 (DutEnvironment.admissible start env k ->
  (forall r,(r<=k)%nat -> controls env s r -> stable env s r) /\
  (StqFastTypeQNoA.rv32im s k ->
   (forall r,(r<=k)%nat -> ~mismatch env s r) ->
   forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   integer_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   branch_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   csr_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   bank_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   regular_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   load_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   store_checks env s r) /\
  (StqFastTypeQNoA.rv32im s k -> forall r,(r<=k)%nat ->
   agreement env s r -> store_outputs env s r) /\
  (StqFastTypeQNoA.rv32im s k ->
   ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
    (forall r,(r<=k)%nat -> ~reproduced env s r /\ remaining_checks env s r))) /\
  (StqFastTypeQNoA.rv32im s k ->
   ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
    ((forall j,(j<k)%nat -> ~return_gap env s j) /\ (forall r,(r<=k)%nat -> other_checks env s r)))) /\
  (StqFastTypeQNoA.rv32im s k ->
   ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
    (forall r,(r<=k)%nat -> agreement env s r))) /\
  (StqFastTypeQNoA.rv32im s k ->
   (forall r,(r<=k)%nat -> instructions env s r /\ ~divergence env s r /\ ~collision env s r) ->
   (forall r,(r<=k)%nat -> PhysicalChecker.checked (fst(s r))) /\
   ((forall r,(r<=k)%nat -> DutTrace.safe (fst(s r))) <->
    (forall r,(r<=k)%nat -> ~PipelineDiagnostics.conflict env s r)))).
Proof.
 destruct (Validation.execution start env) as [s H]. exists s. intro k.
 destruct (H k) as [A [U _]]. split;[exact A|]. split;[exact U|].
 intro V. pose proof (proj1 A V) as L. split;[exact (unbounded _ _ _ _ L)|].
 split;[exact (all_checks _ _ _ _ L)|].
 split.
 { intros N r R. exact (integer_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (branch_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (csr_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (bank_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (regular_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (load_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (store_checks_verified _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split.
 { intros N r R. exact (stores _ _ _ _ (WbRobRetained.prefix _ _ _ _ _ L R)
     ltac:(intros a b T;apply N;lia)). }
 split;[exact (joint_remaining _ _ _ _ L)|].
 split;[exact (joint_split _ _ _ _ L)|].
 split;[exact (joint _ _ _ _ L)|]. intros N D. split;[|exact (verified _ _ _ _ L N D)].
 intros r R. destruct (D r R) as [P [G M]].
 exact (isa _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L R) ltac:(intros a b T;apply N;lia) P G M).
Qed.
End ProofScope.
