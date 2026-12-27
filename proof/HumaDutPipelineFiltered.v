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
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage
 HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords
 HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact
 HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary
 HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutPipelineSv32Load
 HumaDutPipelineBruBusyFault HumaDutKnownMismatch HumaDutPipelineLoadFlushBank
 HumaDutPipelineTrapEvent HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent
 HumaDutPipelineIntegerBundle HumaDutPipelineConsumer HumaDutPipelineDualWitness
 HumaDutPipelineDirect HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineDualChecker
 HumaDutPipelineStoreSplit HumaDutPipelineLoadField HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutAddMove HumaDutStqDataVersion.
From Huma Require Import HumaDutPipelineBranchBefore.
From Huma Require Import HumaDutPipelineStoreBefore.
From Huma Require Import HumaDutPipelineLoadFieldReference HumaDutPipelineLoadEffective
 HumaDutPipelineStorePhysical HumaDutLdTrace.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPipelineLoadLane HumaDutPipelineLoadVirtual
 HumaDutExLoadReplay HumaDutExLoadFields HumaDutEdgeRetire HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutPipelineIntegerBefore.
From Huma Require Import HumaDutPipelineLoadDeliveryExact.
Module PipelineFiltered.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition alu:=PipelineDualWitness.collision s j i ->
 ~PipelineDirect.free s j i x -> PipelineIntegerBefore.writeback env s j.
Definition branch:=PipelineBruBusyWitness.collision s j i ->
 PipelineRetirement.independent env s j=false -> PipelineBranchBefore.target env s j.
Definition load_pa:=bitSlice (LdTrace.report old i) 38 70=
 PipelineStorePhysical.compose old i (PipelineLoadEffective.address env s j).
Definition consumers:=
 (GprPositiveLookup.encoding x -> alu) /\
 (PipelineBranch.supported x -> branch) /\
 (StqProtocol.stores (LoadHistory.key x)=true -> PipelineStoreBefore.conditions env s j) /\
 (LoadHistory.loads (LoadHistory.key x)=true ->
  PipelinePulseFinal.witness env s j -> load_pa).
Definition load_value:=bitSlice x 7 12<>0 ->
 PipelineLoadExtract.extract (LoadHistory.key x)
   (PipelineLoadExtract.lane (bitSlice (LdTrace.report old i) 6 38)
     (PipelineLoadEffective.address env s j))=ExLoadReplay.read s j i.
Definition returned:=
 (PipelinePulseFinal.witness env s j -> load_value) /\
 (~PipelinePulseFinal.witness env s j -> PipelineLoadBoundary.transfer env s j).
Definition delivery:=LoadHistory.loads (LoadHistory.key x)=true -> PipelineLoadDeliveryExact.delivered env s j.
Definition dependent:=PipelineImpact.affected env s j /\ PipelineRetirement.independent env s j=false.
Definition outputs:=delivery /\ (dependent -> consumers).
Lemma base_zero:PipelineRetirement.independent env s j=true ->
 LoadHistory.loads (LoadHistory.key x)=true -> ~PipelinePulseFinal.witness env s j.
Proof.
 intros B K (k&b&h&a&m&l&_&NZ&_).
 unfold PipelineRetirement.independent in B;cbv zeta in B. fold i x in B.
 rewrite (StqFastTypeStore.load_opcode _ K) in B.
 change ((bitSlice x 15 20 =? 0)=true) in B.
 unfold AddMove.version in NZ. fold i x old in NZ. rewrite B in NZ. contradiction.
Qed.
Lemma exposed (K:LoadHistory.loads (LoadHistory.key x)=true):
 PipelinePulseFinal.witness env s j -> dependent.
Proof.
 intro W. split;[exact (PipelineConsumer.load _ _ _ K W)|].
 destruct (PipelineRetirement.independent env s j) eqn:B;[contradiction (base_zero B K W)|reflexivity].
Qed.
Lemma independent:PipelineRetirement.independent env s j=true -> consumers.
Proof.
 intro B. split.
 - intros _ _ NF. exfalso. apply NF. unfold PipelineDirect.free.
   unfold PipelineRetirement.independent in B;cbv zeta in B. fold i x in B.
   destruct (Z.eq_dec (bitSlice x 7 12) 0) as [R|R];[now left|right].
   rewrite (proj2 (Z.eqb_neq _ _) R) in B. split;intro O;rewrite O in B.
   + change ((bitSlice x 15 20 =? 0)=true) in B. left;now apply Z.eqb_eq.
   + change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in B.
     now rewrite andb_true_iff,!Z.eqb_eq in B.
 - split;[intros _ _ R;congruence|]. split.
   + intro K. unfold PipelineRetirement.independent in B;cbv zeta in B. fold i x in B.
     rewrite (StqFastTypeStore.store_opcode _ K) in B.
     change ((bitSlice x 15 20 =? 0) && (bitSlice x 20 25 =? 0)=true) in B.
     apply andb_prop in B as [G H]. split;intros (a&b&_&NZ&_).
     * unfold AddMove.version in NZ. fold i x old in NZ. rewrite G in NZ. cbn in NZ. lia.
     * unfold StqDataVersion.rs2 in NZ. fold i x old in NZ. rewrite H in NZ. contradiction.
   + intros K W. contradiction (base_zero B K W).
Qed.
Lemma expand:outputs <-> delivery /\ (PipelineImpact.affected env s j -> consumers).
Proof.
 split;intros [D H];split;try exact D.
 - intro A. destruct (PipelineRetirement.independent env s j) eqn:B.
   + exact (independent B).
   + exact (H (conj A B)).
 - intros [A _]. exact (H A).
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis I:IrqWinner.admits old.
Hypothesis Arb:CsrIrq.arbitration old st.
Let Port:=proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) Arb).
Local Lemma either P Q : (P \/ ~P) -> (Q \/ ~Q) -> (P \/ Q) \/ ~(P \/ Q).
Proof. tauto. Qed.
Local Lemma both P Q : (P \/ ~P) -> (Q \/ ~Q) -> (P /\ Q) \/ ~(P /\ Q).
Proof. tauto. Qed.
Local Lemma implies P Q : (P \/ ~P) -> (Q \/ ~Q) -> (P -> Q) \/ ~(P -> Q).
Proof. tauto. Qed.
Lemma free:PipelineDirect.free s j i x \/ ~PipelineDirect.free s j i x.
Proof.
 unfold PipelineDirect.free. repeat first [apply either|apply both|apply implies|apply Z.eq_decidable].
Qed.
Lemma integer_exact (F:word old 89879=0) (K:GprPositiveLookup.encoding x):
 PipelineIntegerWalk.result env s j <-> (PipelineImpact.affected env s j -> alu).
Proof.
 split.
 - intros R _ C NF. apply (proj1 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I
     (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) Port) NF)).
   destruct (PipelineRetirement.independent env s j) eqn:D.
   + exact (PipelineIntegerBundle.writeback _ _ _ _ L E N0 K T Arb (fun _=>D)).
   + exact (R C D).
 - intros R C _. destruct free as [U|U].
   + pose proof (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) Port) as A.
     exact (proj1 (PipelineIntegerBundle.value _ _ _ _ L E N0 K T Arb)
       (PipelineDualChecker.priority _ _ _ _ L E N0 K F I A (or_intror U) 69%nat ltac:(lia))).
   + apply (proj2 (PipelineIntegerBefore.exact _ _ _ _ L E N0 K F I
       (proj1 (PipelineFetchReport.integer25 _ _ _ _ L E N F I K) Port) U)).
     exact (R (PipelineConsumer.arithmetic _ _ _ _ L N0
       (PipelineDualWitness.refine_collision _ _ _ _ L E N0 C)) C U).
Qed.
Lemma branch_pc (F:word old 89879=0) (K:PipelineBranch.supported x):
 PipelineBranchTarget.target old st i <-> PipelineBranchBefore.target env s j.
Proof.
 pose proof (proj1 (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 F I K) Port)) as Y.
 rewrite (PipelineFetchReport.selected _ _ _ _ L) in Y.
 exact (PipelineBranchBefore.next _ _ _ _ L E N T I K Y).
Qed.
Lemma load_write (K:LoadHistory.loads (LoadHistory.key x)=true):
 PipelineLoadWrite.value env s j <-> load_value.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineLoadVirtual.route _ _ H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)
    (PipelineLoadFieldReference.enabled _ _ _ _ L E N T Arb K)) as A.
 pose proof (proj2 (proj2 (ExLoadFields.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L)
    (proj1 (Slots.on_trace _ _ _ _ L))))) as R.
 unfold PipelineLoadWrite.value,load_value,PipelineLoadExtract.lane.
 fold i x old in R |- *.
 rewrite (PipelineLoadExtract.selection _ _ H _ K),(PipelineLoadLane.shift _ _ H),
  (PipelineLoadLane.selected _ _ _ _ L),<-A,(PipelineLoadFieldReference.effective _ _ _ _ L E N T Arb K),R.
 split;intros Y Z;specialize (Y Z);[injection Y as D;exact D|exact (f_equal (@Some BinNums.Z) Y)].
Qed.
Lemma return_exact (K:LoadHistory.loads (LoadHistory.key x)=true):
 PipelineLoadWrite.value env s j <-> returned.
Proof.
 pose proof (PipelineLoadFlushValue.transfer_exact _ _ _ _ L E N0 T Arb K) as X.
 rewrite (load_write K). split.
 - intro V. split;[exact (fun _=>V)|].
   intro No. exact (proj1 (X No) (proj2 (load_write K) V)).
 - intros [Hit Clear] NZ.
   (* Decide the data equality only. No decidability of the history is required. *)
   match goal with |- ?a = ?b => destruct (Z.eq_dec a b) as [Eq|Ne] end;[exact Eq|].
   assert (No:~PipelinePulseFinal.witness env s j) by (intro W;exact (Ne (Hit W NZ))).
   exact (proj1 (load_write K) (proj2 (X No) (Clear No)) NZ).
Qed.
Lemma load_address (K:LoadHistory.loads (LoadHistory.key x)=true):
 PipelineLoadField.address env s j <-> load_pa.
Proof.
 unfold PipelineLoadField.address,load_pa.
 rewrite (PipelineLoadFieldReference.address _ _ _ _ L E N T Arb K). reflexivity.
Qed.
Lemma delivered (K:LoadHistory.loads (LoadHistory.key x)=true):
 (PipelineImpact.affected env s j -> consumers) ->
 PipelineLoadDeliveryExact.delivered env s j -> PipelineLoadWrite.value env s j.
Proof.
 intros H D. apply (PipelineLoadDeliveryExact.sufficient _ _ _ _ L E N0 T Arb K);[|exact D].
 apply (proj1 (PipelineLoadField.fields _ _ _ _ L E N T K)).
 apply (proj2 (PipelineLoadFieldMapped.simplify _ _ _ _ L E N0 T Arb K)).
 intro W. exact (proj2 (load_address K)
   (proj2 (proj2 (proj2 (H (PipelineConsumer.load _ _ _ K W)))) K W)).
Qed.
Lemma exact (F:word old 89879=0):PipelineRegularReport.outputs env s j <-> outputs.
Proof.
 rewrite expand. split.
 - intros (G&B&S0&U). split.
   { intro K. apply (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N0 T Arb K).
     destruct (proj1 (U K)) as [V|[S1 C]];[exact V|].
     exact (PipelineLoadFlushValue.value _ _ _ _ L E N0 T Arb K S1 C). }
   intro H.
   split;[intro K;exact (proj1 (integer_exact F K) (G K) H)|].
   split;[intros K C _;exact (proj1 (branch_pc F K) (B K C))|]. split;intro K.
   + pose proof (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) Port) as D.
     apply (proj1 (PipelineStoreBefore.exact _ _ _ _ L E N0 F I K D)).
     exact (proj1 (PipelineStoreSplit.exact _ _ _ _ L E N0 F I K D) (S0 K)).
   + intro W. apply (proj1 (load_address K)). exact (proj1 (PipelineLoadField.fields _ _ _ _ L E N T K) (proj2 (U K) W)).
 - intros [U H]. split.
   + intro K. apply (proj2 (integer_exact F K)). intro Y. exact (proj1 (H Y) K).
   + split.
     * intros K C. destruct (PipelineRetirement.independent env s j) eqn:D.
       -- exact (PipelineBranchIndependent.target _ _ _ _ L E N0 K F I Port D).
       -- pose proof (PipelineConsumer.control _ _ _ _ L N0
           (PipelineBruBusyWitness.refine_collision _ _ _ _ L E N0 C)) as Y.
          exact (proj2 (branch_pc F K) (proj1 (proj2 (H Y)) K C D)).
     * split.
       -- intros K C. pose proof (PipelineConsumer.store _ _ _ K C) as Y.
          pose proof (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) Port) as D.
          exact (PipelineStoreSplit.sufficient _ _ _ _ L E N0 F I K D
            (proj2 (PipelineStoreBefore.exact _ _ _ _ L E N0 F I K D) (proj1 (proj2 (proj2 (H Y))) K))).
       -- intro K. split;[left;exact (delivered K H (U K))|]. intro W.
          pose proof (PipelineConsumer.load _ _ _ K W) as Y.
          exact (proj2 (PipelineLoadField.fields _ _ _ _ L E N T K)
            (proj2 (load_address K) (proj2 (proj2 (proj2 (H Y))) K W))).
Qed.
Definition result:=outputs.
Lemma load (K:LoadHistory.loads (LoadHistory.key x)=true):
 (PipelineLoadExact.fields env s j /\ PipelineLoadWrite.value env s j <-> outputs).
Proof.
 rewrite expand, (PipelineLoadFieldMapped.simplify _ _ _ _ L E N0 T Arb K).
 setoid_rewrite (load_address K).
 split.
 - intros [A V]. split;[intros _;exact (PipelineLoadDeliveryExact.necessary _ _ _ _ L E N0 T Arb K V)|].
   intro H. pose proof (StqFastTypeStore.load_opcode _ K) as O.
   split;[intro G;unfold GprPositiveLookup.encoding,GprPositiveLookup.legal in G;
     rewrite O in G;intuition discriminate|].
   split;[intros [B _];unfold NpcDeepVector.legal in B;rewrite O in B;intuition discriminate|].
   split;[intro S;pose proof (StqFastTypeStore.store_opcode _ S);congruence|].
   intros _. exact A.
 - intros [D H]. split.
   + intro W. exact (proj2 (proj2 (proj2 (H (PipelineConsumer.load _ _ _ K W)))) K W).
   + exact (delivered K H (D K)).
Qed.
Theorem report:PipelineRegular.operation env s j ->
 (PhysicalChecker.checked st <-> CsrPathExact.required env s j i /\ WalkMode.records old st i /\ result).
Proof.
 intro Q. unfold st. rewrite (PipelineRegularReport.checker _ _ _ _ L E N0 I Arb Q).
 unfold PipelineRegularReport.agreement,result. fold old.
 destruct (Z.eqb_spec (word old 89879) 0) as [F|F].
 - rewrite (exact F). reflexivity.
 - pose proof (proj2 (PipelineRegular.classify _ _ _ _ L E N0 T (proj2 Q) F)) as K.
   rewrite (load K). reflexivity.
Qed.
End Trace.
End PipelineFiltered.
