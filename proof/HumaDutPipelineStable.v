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
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable
 HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential
 HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe
 HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport
 HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired
 HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
Module PipelineStable.
Import PipelineClosure PipelineRetirement Bus Frame.
Section Step.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
(* No dependence on the physical response data, queue history or pulse
   consistency. The excluded port numbers depend on the actual opcode. *)
Definition domain:=CsrIrq.taken old=false ->
 ordinary s j /\ PipelineDirect.direct old /\
 (GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
  (StqStaMode.direct old=true /\
    (StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true))).
Definition affected (n:nat):=
 (GprPositiveLookup.encoding x /\ (69<=n)%nat) \/
 (PipelineBranch.supported x /\ n=24%nat) \/
 (StqProtocol.stores (LoadHistory.key x)=true /\
  (n=21%nat \/ n=23%nat /\ bitSlice x 20 25<>0)) \/
 (LoadHistory.loads (LoadHistory.key x)=true /\
  (n=19%nat \/ n=20%nat \/ (69<=n)%nat /\ bitSlice x 7 12<>0)).
Lemma weaken:supported env s j -> domain.
Proof. intros P T. destruct (P T) as [A [D O]]. unfold opcode in O. fold old i x in O. tauto. Qed.
Variables (init:State).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis D:PipelineDirect.direct old.
Let B:PipelineDirect.entry old:=conj F (conj I D).
Lemma common_memory n:NormalBank.common old st i (Sequential.fetch env s j i) ->
 FrontTranslation.memory env s j -> ~KnownMismatch.seip env s j i ->
 (n<71)%nat -> ((17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n) ->
 PhysicalEvent.passes st n.
Proof.
 intros C V G R U.
 destruct (lt_dec n 2) as [T|T];[exact (NormalBank.parcels _ _ _ _ L C n T)|].
 pose proof (proj1 (NormalBank.details _ _ _ C)) as Arb.
 destruct (lt_dec n 12) as [Y|Y].
 { pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as A.
   pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
      (or_intror (conj (or_intror A) V)))) as Tr.
   exact (WalkMode.on_event _ _ _ _ L E Arb
     (fun _=>Refinement.translation_records _ _ _ _ L E Tr) n ltac:(lia)). }
 destruct (lt_dec n 17) as [J|J];[exact (NormalBank.fences _ _ _ _ L E C n ltac:(lia))|].
 destruct (Nat.eq_dec n 25) as [->|O].
 { exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L Arb) 25%nat ltac:(lia)). }
 destruct (le_dec 26 n);[|apply U;lia]. destruct (le_dec n 61);[|apply U;lia].
 exact (proj2 (PipelinePassive.exact_bank _ _ _ _ L E C n ltac:(lia))
     (fun _=>proj2 (KnownMismatch.seip_iff env s j i) G)).
Qed.
Lemma common n:NormalBank.common old st i (Sequential.fetch env s j i) ->
 (PipelineWalk.access x -> StqStaMode.direct old=true) -> ~KnownMismatch.seip env s j i ->
 (n<71)%nat -> ((17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n) ->
 PhysicalEvent.passes st n.
Proof.
 intros C W. exact (common_memory n C (PipelineDirect.translation _ _ _ _ L E N B W)).
Qed.
Lemma fixed n:(n<71)%nat -> ~affected n -> ~KnownMismatch.seip env s j i ->
 (GprPositiveLookup.encoding x \/
  (PipelineBranch.supported x /\ word st 215646=0) \/
  (StqStaMode.direct old=true /\ FaultData.aligned st /\
    (StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true))) ->
 PhysicalEvent.passes st n.
Proof.
 intros R A G [K|[[K Y]|[M [Y [K|K]]]]];unfold affected in A.
 - pose proof (PipelineDirect.clear _ _ _ _ L E N B K) as C.
   unshelve eapply (common n (Arithmetic.common _ _ _ _ L E
    (PipelineArithmetic.normal_clear _ _ _ _ L N E (conj C K))) _ G R).
   + intros [X|X];destruct K as [O|[O|[[O _]|[O _]]]];congruence.
   + intro T. apply (PipelineIntegerReport.controls _ _ _ _ L N E C K n).
     assert (~(69<=n)%nat) by tauto. lia.
 - destruct (PipelineBruBusyStable.facts _ _ _ _ L E N0 F I K D Y) as [C Z].
   unshelve eapply (common n C _ G R).
   + intros [X|X];destruct (proj1 K) as [O|[O|O]];congruence.
   + intro T. apply Z. assert (n<>24%nat) by tauto. lia.
 - pose proof (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K)
     (proj2 (PipelineStoreFault.port _ _ _ _ L E N B K M) Y)) as S0.
   apply (common n (PipelineStoreChecker.common _ _ _ _ L E N0 F I K S0) (fun _=>M) G R).
   intros T. destruct S0 as [V [_ P]].
   apply (PipelineSv32Store.priority _ _ _ _ L E N F I K n V Y P T).
   + intro X. exfalso. tauto.
   + intro X. left. fold i x. destruct (Z.eq_dec (bitSlice x 20 25) 0);tauto.
 - assert (n<>19%nat /\ n<>20%nat) by tauto.
   destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|Z].
   + exact (PipelineLoadCommon.zero _ _ _ _ L E N0 F I K D M Y G Z n ltac:(lia)).
   + assert (~(69<=n)%nat) by tauto.
     exact (PipelineLoadCommon.direct _ _ _ _ L E N0 F I K D M Y G n ltac:(lia)).
Qed.
End Step.
Definition controls env s k:=forall j,S j=k -> PipelineClosure.selected env s j ->
 domain env s j /\ ~mismatch env s j.
Definition pending env (s:nat->IFF) k n:=exists j,S j=k /\ PipelineClosure.selected env s j /\
 CsrIrq.taken (fst(s j))=false /\ affected env s j n.
Definition store_signals (env:nat->State) (s:nat->IFF) k:=forall j,S j=k ->
 let old:=fst(s j) in let st:=fst(s k) in let i:=Slots.slot (env k) in
 PipelineClosure.selected env s j -> CsrIrq.taken old=false ->
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j i)))=true ->
 DutTrace.signal st 103987 1 1 /\ StqFastTypeQBSingleChecker.masks old st i.
Lemma aligned st:~~FaultData.aligned st -> FaultData.aligned st.
Proof.
 unfold FaultData.aligned;cbv zeta. intro H. split;intro W;
 match goal with |- ?z=0 => destruct (Z.eq_dec z 0) as [Z|Z];[exact Z|exfalso;apply H;tauto] end.
Qed.
Lemma checker_port st n:PhysicalChecker.checked st -> (n<71)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C T. unfold PhysicalChecker.checked in C. apply Forall_concat in C.
 exact (proj1 (Forall_nth _ _) C n [] T).
Qed.
Theorem ports init env s k:DutTrace.legal init env s k -> controls env s k ->
 store_signals env s k /\
 (forall n,(n<71)%nat -> ~pending env s k n -> PhysicalEvent.passes (fst(s k)) n).
Proof.
 intros L C. split.
 - intros j J. subst k. intros old st i E T K.
   destruct (C j eq_refl E) as [A G]. unfold mismatch in G. fold old st i in G. rewrite T in G.
   destruct (A T) as [[N [F I]] [D _]].
   assert (R:StqFastTypeQNoA.rv32im s j) by (intros a b X;apply N;lia).
   split;[exact (PipelineStoreMasks.enable _ _ _ _ L E R F I K)|].
   apply (PipelineStoreStrobe.masks _ _ _ _ L E R F I K).
   apply (proj2 (PipelineSv32Store.store25 _ _ _ _ L E R F I K)).
   split;[unfold PipelineFetchReport.accepts;cbv zeta;rewrite (PipelineDirect.off s j (conj F (conj I D)));reflexivity|].
   split;[apply aligned;tauto|].
   destruct (proj1 (C j eq_refl E) T) as [_ [_ [B|[B|[M _]]]]].
   + pose proof (StqFastTypeStore.store_opcode _ K) as X. fold old i in B.
     destruct B as [Z|[Z|[[Z _]|[Z _]]]];congruence.
   + pose proof (StqFastTypeStore.store_opcode _ K) as X. fold old i in B.
     destruct (proj1 B) as [Z|[Z|Z]];congruence.
   + unfold PipelineSv32Store.permit. now rewrite M.
 - intros n R U. destruct k as [|j].
   + apply checker_port;[apply (Retirement.on_trace _ _ _ _ L);intros m J;discriminate|exact R].
   + destruct (Frame.at_edge _ _ _ _ L) as [d H].
     destruct (ReadTrace.active_dec _ _ H) as [B|B].
     2:exact (checker_port _ _ (PhysicalGuard.disabled _ _ _ _ L B) R).
     pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
     destruct (C j eq_refl E) as [A G]. unfold mismatch in G.
     destruct (CsrIrq.taken (fst(s j))) eqn:T.
     * apply checker_port;[|exact R]. apply (proj2 (exact_step _ _ _ _ _ L E (interrupt env s j T))).
       intros [_ Z]. exact (G Z).
     * destruct (A T) as [[N [F I]] [D O]].
       apply (fixed env s j init L E N F I D n R).
       -- intro Y. apply U. exists j. auto.
       -- rewrite (pin env s j init L E). tauto.
       -- destruct O as [K|[K|[M K]]];[now left|right;left|right;right].
          ++ split;[exact K|]. destruct (Z.eq_dec (word (fst(s(S j))) 215646) 0);tauto.
          ++ split;[exact M|]. split;[apply aligned;tauto|exact K].
Qed.
Local Lemma either P Q:(P \/ ~P) -> (Q \/ ~Q) -> ((P \/ Q) \/ ~(P \/ Q)).
Proof. tauto. Qed.
Local Lemma both P Q:(P \/ ~P) -> (Q \/ ~Q) -> ((P /\ Q) \/ ~(P /\ Q)).
Proof. tauto. Qed.
Local Lemma bool_case b:b=true \/ b<>true.
Proof. destruct b;auto. Qed.
Lemma affected_dec env s j n:affected env s j n \/ ~affected env s j n.
Proof.
 unfold affected;cbv zeta.
 repeat first [apply either|apply both|apply bool_case|solve [unfold GprPositiveLookup.encoding,GprPositiveLookup.legal;lia]|
   solve [unfold PipelineBranch.supported,NpcDeepVector.legal,NpcDeepRob.valid;lia]|lia].
Qed.
Theorem complete init env s k:DutTrace.legal init env s k -> controls env s k ->
 (PhysicalChecker.checked (fst(s k)) <->
 forall n,(n<71)%nat -> pending env s k n -> PhysicalEvent.passes (fst(s k)) n).
Proof.
 intros L C. split;[intros X n T _;exact (checker_port _ _ X T)|].
 intro X. apply PhysicalChecker.collect. intros n T.
 destruct k as [|j].
 - apply (proj2 (ports _ _ _ _ L C) _ T). intros [j [E _]]. discriminate.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (ReadTrace.active_dec _ _ H) as [B|B].
   2:exact (checker_port _ _ (PhysicalGuard.disabled _ _ _ _ L B) T).
   pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) B) as E.
   destruct (CsrIrq.taken (fst(s j))) eqn:V.
   + apply (proj2 (ports _ _ _ _ L C) _ T). intros (r&J&_&K&_). injection J as ->. congruence.
   + destruct (affected_dec env s j n) as [A|A].
     * apply (X n T). exists j. auto.
     * apply (proj2 (ports _ _ _ _ L C) _ T). intros (r&J&_&_&K). injection J as ->. contradiction.
Qed.
End PipelineStable.
