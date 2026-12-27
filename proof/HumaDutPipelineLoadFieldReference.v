From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutReadRoute HumaDutLdClass.
From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultData HumaDutLoadHistory.
From Huma Require Import HumaDutPtwNextInputs HumaDutWalkNext HumaDutPtwNextRefResult
 HumaDutWalkNextGate HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineStoreFault
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPtwNextAccess.
From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport HumaDutPipelineStoreMasks
 HumaDutLdFault HumaDutStqStaMode HumaDutWalkNextGate HumaDutPtwNextInputs HumaDutWalkNext.
From Huma Require Import HumaDutPtwDataChild HumaDutPipelineDataReport HumaDutPtwNextRefResult.
From Huma Require Import HumaDutPipelineDataReport HumaDutPtwDataFlags HumaDutPtwDataChild
 HumaDutPtwNextRefFault HumaDutLoadAddress HumaWalkChecker.
From Huma Require Import HumaDutPipelineStorePhysical HumaDutPipelineLoadEffective
 HumaDutPipelineLoadReport HumaDutPipelineLoadPorts HumaDutPipelineSv32Load.
From Huma Require Import HumaDutSequential.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutStqFastTypeStore
 HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode.

From Huma Require Import HumaDutLoadAddress HumaDutSeqCompare HumaDutNpcNextIndirect
 HumaDutPipelineOperandDecode HumaDutPipelineOperandReference HumaDutPipelineOperandUse
 HumaDutStqDataVersion HumaDutAddMove HumaDutPipelineLoadVirtual HumaDutPipelineLoadImm.
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutCsrNormalStep HumaDutLdStep HumaDutLdEnable
 HumaDutPipelineLoadPhysical HumaDutCsrIrq.
Module PipelineLoadFieldReference.
Import PipelineStorePhysical PipelineSv32Load.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Let Active:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma enabled:LoadDecode.enabled st=true.
Proof. exact (proj1 (PipelineLoadFlushPorts.enabled _ _ _ _ L E N Tr Arb K)). Qed.
Lemma safe: FaultData.aligned st /\ permit old i=true.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof Active as Act.
 pose proof (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)
   (proj2 (CsrNormal.selectors _ _ _ H Act Arb Tr))) as Z0.
 pose proof enabled as Z1. unfold LoadDecode.enabled in Z1.
 rewrite !andb_true_iff in Z1. destruct Z1 as [[B S0] _].
 enough (M0:word st 99521=0 <-> FaultData.aligned st /\ permit old i=true) by exact (proj1 M0 Z0).
 assert (M:LdClass.memory st) by (left;exact S0).
 assert (Non:LoadDecode.store st=false).
 { destruct (LoadDecode.store st) eqn:J;[rewrite (LoadDecode.exclusive _ J) in S0;discriminate|reflexivity]. }
 rewrite (FaultData.vector d st H Act B M).
 enough (W:FaultData.aligned st -> FaultData.permitted st=permit old i).
 { split;intros [A U];split;[exact A|rewrite <- W;assumption|exact A|rewrite W;assumption]. }
 intro A.
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))),Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 rewrite (PtwDataPermit.circuit d st H Act).
 unfold PtwDataPermit.allowed,LoadDecode.writing,permit.
 pose proof (PipelineDataReport.mode _ _ _ _ L) as Mode. fold st old in Mode.
 pose proof (PtwDataChild.selected _ _ _ _ L) as Child.
 change (word st 104328=bitSlice (WalkNext.data old i) 0 32) in Child.
 rewrite B,Non,T,X,(proj1 Mode),(proj2 Mode),Child. destruct (StqStaMode.direct old);reflexivity.
Qed.
Lemma effective:LoadAddress.va st=PipelineLoadEffective.address env s j.
Proof.
 pose proof Active as Act. pose proof enabled as Z.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold st. rewrite (PipelineLoadVirtual.sum _ _ H Act Z), (PipelineLoadImm.bus _ _ H Act Z). fold st.
 unfold LoadDecode.enabled in Z. apply andb_true_iff in Z as [Acc _].
 apply andb_true_iff in Acc as [Acc _].
 assert (Instr:x=word st 209152).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as W. fold st i in W. rewrite Acc in W.
   unfold st,i in W. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W. exact (eq_sym W). }
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M U]. fold i x in U.
 pose proof (PipelineOperandReference.operand _ _ _ _ L E Acc M false
  (PipelineLoadEffective.uses _ (eq_ind _ (fun a=>LoadHistory.loads (LoadHistory.key a)=true) K _ U))) as P.
 change (SeqCompare.a st=StqDataVersion.fetch s (AddMove.version old j i (Sequential.fetch env s j i))) in P.
 rewrite <-U in P. rewrite P,<-Instr. reflexivity.
Qed.
Theorem address:LoadAddress.address st=compose old i (PipelineLoadEffective.address env s j).
Proof.
 pose proof effective as Y. destruct safe as [A W]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof Active as Act. pose proof enabled as Z0.
 pose proof (LoadDecode.no_store _ Z0) as S0. unfold LoadDecode.enabled in Z0.
 rewrite !andb_true_iff in Z0. destruct Z0 as [[B D0] _].
 assert (M:LdClass.memory st) by (left;exact D0).
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 destruct (PtwDataFlags.level_true d st H Act) as [R D].
 pose proof (PtwDataFlags.level_false d st H Act) as U.
 destruct (PipelineDataReport.mode _ _ _ _ L) as [G J]. fold st old in G,J.
 unfold LoadAddress.address,LoadAddress.translated,LoadAddress.page4k,LoadAddress.upper_leaf,
   LoadAddress.mega,compose. cbv zeta. change (flag st 99402=true && negb (StqStaMode.direct old)) in T. rewrite T,Y. cbn [andb].
 unfold PipelineSv32Load.permit in W. fold old i in W.
 destruct (StqStaMode.direct old);[reflexivity|].
 destruct (PipelineLoadPhysical.pick _ _ _ _ W) as [C M0].
 pose proof (PtwDataChild.selected _ _ _ _ L) as X0. fold st old i in X0.
 unfold LoadDecode.writing in R,U. rewrite B,S0,G,J,X in R. rewrite B,S0,G,J,X0 in U.
 rewrite D,U,R,X0,X. cbn [andb].
 destruct (PtwRefFault.table (bitSlice (WalkNext.data old i) 65 97)) eqn:Z1.
 - rewrite (C eq_refl). reflexivity.
 - rewrite (M0 eq_refl). reflexivity.
Qed.
End Report.
End PipelineLoadFieldReference.
