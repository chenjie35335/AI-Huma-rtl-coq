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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLdClass.
From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutPtwNextInputs HumaDutWalkNext HumaDutIrqWinner HumaDutOrdinaryEntry
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport HumaDutPipelineStoreMasks
 HumaDutLdFault HumaDutStqStaMode HumaDutPtwNextInputs HumaDutWalkNext.
From Huma Require Import HumaDutPipelineDataReport HumaDutPipelineStoreReport
 HumaDutPipelineSv32Store HumaDutPtwDataFlags HumaDutPtwDataChild HumaDutPtwNextRefFault
 HumaDutStqStaReference HumaDutLoadAddress HumaWalkChecker.
From Huma Require Import HumaDutNpcDeepStaTlbDispRef HumaDutNpcDeepStaTlbDispValue
 HumaDutNpcDeepStaTlbDispDecode HumaDutStqFastTypeStore HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQOrigin HumaDutStqStaStage
 HumaDutStqStaReg HumaDutEdge HumaDutPc.
From Huma Require Import HumaDutPipelineOperandReference HumaDutPipelineOperandDecode HumaDutPipelineWidth
 HumaDutStqDataVersion HumaDutAddMove HumaDutSeqCompare HumaDutPipelineRegisterReference.
Module NpcDeepStaTlbRsReference.
Lemma usage x:StqProtocol.stores (LoadHistory.key x)=true -> PipelineOperandDecode.uses x false.
Proof.
 intro K. pose proof (StqFastTypeStore.store_opcode _ K) as O.
 unfold PipelineOperandDecode.uses. rewrite O.
 change (bitSlice x 12 15) with (LoadHistory.funct3 x).
 rewrite <- StqStaReference.key_funct. unfold StqProtocol.stores in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [<-|[<-|<-]];reflexivity.
Qed.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem base : PipelineStoreReport.safe env s j ->
 SeqCompare.a st=StqDataVersion.fetch s (AddMove.version old j i x).
Proof.
 intros [V _]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
 destruct (FaultFetch.clear d st H Act (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) V) as [B _].
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M J]. unfold i in J.
 pose proof (PipelineOperandReference.operand _ _ _ _ L E B M false ltac:(rewrite <-J;exact (usage x K))) as Y.
 rewrite <-J in Y. exact Y.
Qed.
End Store.
End NpcDeepStaTlbRsReference.
