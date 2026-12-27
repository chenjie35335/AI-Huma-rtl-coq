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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutArithmetic HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultVector HumaDutFaultFetch HumaDutFaultMemory
 HumaDutFaultSystem HumaDutFaultBranch HumaDutFaultEcall HumaDutSequential HumaDutFetchLine
 HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultPage HumaDutFaultData HumaDutStqProtocol
 HumaDutLoadHistory HumaDutRefinement HumaDutFetchValid.
From Huma Require Import HumaDutPtwNextLineRecords HumaDutPtwNextInputs
 HumaDutWalkNext HumaDutPtwNextRefFault HumaDutPtwNextRefChild HumaDutPtwNextRefRoot
 HumaDutPtwNextPhysical HumaDutPtwNextRefResult HumaDutWalkNextGate HumaDutWalkNextMode
 HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineStoreFault HumaDutPipelineWidth
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutFaultArithmetic
 HumaDutPipelineIntegerReport HumaDutPipelineDirect HumaDutPipelineNormal.
From Huma Require Import HumaDutPipelineEnable HumaDutPipelineStore HumaDutIrqExact
 HumaDutLdEnable HumaDutCsrIrq HumaDutKnownMismatch HumaDutPtwNextAccess HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutWalkNextRef HumaDutWalkNextPa
 HumaDutPtwNextQuery HumaWalkChecker.
From Huma Require Import HumaDutPipelineFetchExact HumaDutPtwDataFlags HumaDutLoadAddress.
From Huma Require Import HumaDutPipelineTrapFence HumaDutPipelineZicsrPermit HumaDutStqStaMode
 HumaDutLoadHistory HumaDutLoadDecode HumaDutLdClass HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA HumaDutPipelineFetchFault HumaDutPipelineFetchBypass.
From Huma Require Import HumaDutPipelineDataEffective.
Module PipelineWalkRequest.
Definition width k:=if k=?8227 then 32 else if k=?4131 then 16 else if k=?35 then 8 else LoadHistory.bits k.
Definition request old i x v:=
 let k:=LoadHistory.key x in
 PipelineFetchReport.accepts old i=true /\
 (StqProtocol.stores k=true \/ LoadHistory.loads k=true) /\
 StqStaMode.direct old=false /\
 (width k=32 -> v mod 4=0) /\ (width k=16 -> v mod 2=0).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis I:CsrIrq.taken old=false.
Lemma fetch:PipelineFetchExact.records old st i <->
 (PtwLineRecords.enabled old=true -> PipelineFetchFault.translated_record old i).
Proof.
 destruct (PtwLineRecords.enabled old) eqn:B.
 - split;[intros R _;exact (proj1 (PipelineFetchFault.enabled _ _ _ _ L B) R)|
    intro R;exact (proj2 (PipelineFetchFault.enabled _ _ _ _ L B) (R eq_refl))].
 - split;[intros _ Z;discriminate Z|intro;exact (PipelineFetchBypass.records _ _ _ _ L E N B)].
Qed.
Lemma accepted:LoadDecode.accepted st=true <-> PipelineFetchReport.accepts old i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 assert (IRQ:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A),<-(proj1 Arb). exact I. }
 unfold old,i. rewrite <-(PipelineFetchReport.selected _ _ _ _ L).
 split;[exact (PipelineTrapFence.fetch d st H)|intro V;exact (proj1 (FaultFetch.clear _ _ H A IRQ V))].
Qed.
Lemma data:WalkGate.ask_d st=true <-> request old i x (PipelineDataEffective.address env s j).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_logic d st H A))) as M.
 pose proof (StqStaMode.synced _ _ _ _ L) as D.
 change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in D.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))) in D.
 unfold WalkGate.ask_d,request. cbv zeta. rewrite M,D,<-accepted.
 unfold LoadDecode.memory. destruct (LoadDecode.accepted st) eqn:Ac;[|split;intros Bad;[discriminate Bad|destruct Bad as [Bad _];discriminate Bad]].
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N Ac) as X. fold st x in X.
 assert (U: LoadDecode.store st=StqProtocol.stores (LoadHistory.key x) /\
   LoadDecode.load st=LoadHistory.loads (LoadHistory.key x) /\ LoadDecode.raw_size st=width (LoadHistory.key x)).
 { unfold LoadDecode.raw_size,LoadDecode.size,LoadDecode.store,LoadDecode.load,hit,width.
   rewrite LoadHistory.canonical,X. rewrite (Z.eqb_sym _ 8227),(Z.eqb_sym _ 4131),(Z.eqb_sym _ 35). repeat split. }
 destruct U as (S0&B&W). rewrite <-S0,<-B,<-W.
 rewrite !andb_true_iff,orb_true_iff,negb_true_iff.
 assert (P:LdClass.memory st -> (flag st 212721=true <-> FaultData.aligned st)).
 { intro Y. fold st in H. rewrite <-(FaultData.alignment _ _ H A Ac Y).
   rewrite (ReadRoute.bit_value _ _ _ _ (gate_neg d st H 213849 828 353 212721 _ ltac:(vm_compute;reflexivity)
       (tap_bit d st H 212721 828 249 ltac:(vm_compute;auto)))),negb_false_iff. tauto. }
 assert (Y:LdClass.memory st -> LoadAddress.va st=PipelineDataEffective.address env s j).
 { intro C. apply (PipelineDataEffective.memory _ _ _ _ L E N).
   fold st. rewrite M. unfold LoadDecode.memory. rewrite Ac. apply andb_true_iff. split;[reflexivity|].
   apply orb_true_iff. unfold LdClass.memory in C. tauto. }
 unfold LdClass.memory,FaultData.aligned in P,Y.
 destruct (LoadDecode.store st || LoadDecode.load st) eqn:R.
 - apply orb_true_iff in R.
   pose proof (proj1 (or_comm _ _) R) as U.
   rewrite <- (Y U), (P U). split.
   + intros [[_ M0] [Align Dir]]. exact (conj eq_refl (conj M0 (conj Dir Align))).
   + intros [_ [M0 [Dir Align]]]. exact (conj (conj eq_refl M0) (conj Align Dir)).
 - apply orb_false_iff in R as [R B0]. rewrite R,B0. split;[intros [[_ [Bad|Bad]] _]|intros [_ [[Bad|Bad] _]]];discriminate Bad.
Qed.
End Step.
End PipelineWalkRequest.
