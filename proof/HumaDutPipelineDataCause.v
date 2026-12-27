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
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineSv32Load
 HumaDutPipelineSv32Store HumaDutPipelineTrapReport HumaDutPipelineTrapFence
 HumaDutModeNextCause HumaDutLdOther HumaDutPipelineDataEffective
 HumaDutPipelineWalkRequest HumaDutPipelineZicsrPermit HumaDutStqProtocol.
Module PipelineDataCause.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.

Hypothesis IRQ:word st 208728=0.
Definition page (b:bool):Z:=if b then 15 else 13.
Definition access (b:bool):=if b then StqProtocol.stores (LoadHistory.key x) else LoadHistory.loads (LoadHistory.key x).
Definition permit (b:bool):=if b then PipelineSv32Store.permit old i else PipelineSv32Load.permit old i.
Let Act:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma gates (B:LoadDecode.accepted st=true) (M:LdClass.memory st) b:
 ModeNextCause.exception st=page b <->
 LoadDecode.store st=b /\ FaultData.aligned st /\ FaultData.permitted st=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (LdOther.excluded d st H M) as (U&J&Q&S0&R&D).
 destruct (LdFault.fetch d st H B) as [P F].
 destruct (LdFault.data d st H M Act B) as (X&Y&W&Z0&OK).
 unfold ModeNextCause.exception.
 rewrite (ReadRoute.bit_value d st _ _ D).
 rewrite (ReadRoute.bit_value d st _ _ P).
 rewrite (ReadRoute.bit_value d st _ _ F).
 rewrite (ReadRoute.bit_value d st _ _ U).
 rewrite (ReadRoute.bit_value d st _ _ J).
 rewrite (ReadRoute.bit_value d st _ _ Q).
 rewrite (ReadRoute.bit_value d st _ _ S0).
 rewrite (ReadRoute.bit_value d st _ _ R).
 rewrite (ReadRoute.bit_value d st _ _ W).
 rewrite (ReadRoute.bit_value d st _ _ Z0).
 rewrite (ReadRoute.bit_value d st _ _ X).
 rewrite (ReadRoute.bit_value d st _ _ Y).

 rewrite <-(FaultData.alignment d st H Act B M),OK.
 assert (G:FaultData.permitted st=false <-> flag st 213711=true).
 { pose proof (FaultData.permission d st H) as V.
   destruct (FaultData.permitted st),(flag st 213711);intuition discriminate. }
 rewrite G. destruct b,(LoadDecode.store st),(flag st 212721),(flag st 213711);cbn [page andb negb];intuition discriminate.
Qed.
Lemma permission (B:LoadDecode.accepted st=true) (M:LdClass.memory st) b
 (W:LoadDecode.store st=b) (A:FaultData.aligned st):
 FaultData.permitted st=permit b.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))),Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 rewrite (PtwDataPermit.circuit d st H Act).
 unfold PtwDataPermit.allowed,LoadDecode.writing,permit,PipelineSv32Store.permit,PipelineSv32Load.permit.
 pose proof (PipelineDataReport.mode _ _ _ _ L) as Mode. fold st old in Mode.
 pose proof (PtwDataChild.selected _ _ _ _ L) as Child.
 change (word st 104328=bitSlice (WalkNext.data old i) 0 32) in Child.
 rewrite B,W,T,X,(proj1 Mode),(proj2 Mode),Child. destruct b,(StqStaMode.direct old);reflexivity.
Qed.

Lemma fields (B:LoadDecode.accepted st=true):
 LoadDecode.store st=StqProtocol.stores (LoadHistory.key x) /\
 LoadDecode.load st=LoadHistory.loads (LoadHistory.key x) /\ LoadDecode.raw_size st=PipelineWalkRequest.width (LoadHistory.key x).
Proof.
 pose proof (PipelineZicsrPermit.instruction _ _ _ _ L E N B) as X. fold st i x in X.
 { unfold LoadDecode.raw_size,LoadDecode.size,LoadDecode.store,LoadDecode.load,hit,PipelineWalkRequest.width.
   rewrite LoadHistory.canonical,X. rewrite (Z.eqb_sym _ 8227),(Z.eqb_sym _ 4131),(Z.eqb_sym _ 35). repeat split. }
Qed.
Lemma exact b:ModeNextCause.exception st=page b <->
 PipelineFetchReport.accepts old i=true /\ access b=true /\ PipelineAccess.aligned env s j /\ permit b=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (V:ModeNextCause.exception st=page b \/ 
    (PipelineFetchReport.accepts old i=true /\ access b=true) -> LoadDecode.memory st=true).
 { intros [C|[Y K]].
   - apply (PipelineTrapReport.active _ _ _ _ L E).
     destruct b;[left|right];exact C.
   - unfold old,i in Y. rewrite <-(PipelineFetchReport.selected _ _ _ _ L) in Y.
     pose proof (proj1 (FaultFetch.clear d st H Act IRQ Y)) as B.
     destruct (fields B) as (U&R&_).
     unfold LoadDecode.memory. rewrite B,U,R. rewrite andb_true_l. apply orb_true_iff.
     destruct b;[left|right];exact K. }
 destruct (LoadDecode.memory st) eqn:Mem.
 2:{ split;[intro C;pose proof (V (or_introl C));discriminate|intros (Y&K&_);pose proof (V (or_intror (conj Y K)));discriminate]. }
 assert (B:LoadDecode.accepted st=true) by exact (proj1 (proj1 (andb_true_iff _ _) Mem)).
 assert (M:LdClass.memory st).
 { apply andb_true_iff in Mem as [_ K]. apply orb_true_iff in K. unfold LdClass.memory. tauto. }
 assert (Y:PipelineFetchReport.accepts old i=true).
 { unfold old,i. rewrite <-(PipelineFetchReport.selected _ _ _ _ L).
   exact (PipelineTrapFence.fetch d st H B). }
 destruct (fields B) as (U&R&W).
 assert (A:FaultData.aligned st <-> PipelineAccess.aligned env s j).
 { pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_paths d st H Act))) as D.
   unfold FaultData.aligned,PipelineAccess.aligned. rewrite W. unfold st.
   rewrite (PipelineDataEffective.memory _ _ _ _ L E N (eq_trans D Mem)). reflexivity. }
 assert (K:LoadDecode.store st=b <-> access b=true).
 { unfold access. rewrite <-U,<-R. destruct b;[reflexivity|].
   split.
   - intros F. destruct M as [Q|Q];[exact Q|congruence].
   - intros F. destruct (LoadDecode.store st) eqn:G;[rewrite (LoadDecode.exclusive _ G) in F;discriminate|reflexivity]. }
 rewrite (gates B M b),<-K,<-A.
 split.
 - intros (G&C&P). rewrite (permission B M b G C) in P. auto.
 - intros (_&G&C&P). rewrite (permission B M b G C). auto.
Qed.
Theorem store:ModeNextCause.exception st=15 <->
 PipelineFetchReport.accepts old i=true /\ StqProtocol.stores (LoadHistory.key x)=true /\
 PipelineAccess.aligned env s j /\ PipelineSv32Store.permit old i=false.
Proof. exact (exact true). Qed.
Theorem load:ModeNextCause.exception st=13 <->
 PipelineFetchReport.accepts old i=true /\ LoadHistory.loads (LoadHistory.key x)=true /\
 PipelineAccess.aligned env s j /\ PipelineSv32Load.permit old i=false.
Proof. exact (exact false). Qed.
End Report.
End PipelineDataCause.
