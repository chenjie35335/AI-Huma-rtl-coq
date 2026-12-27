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

From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutSequential.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutStqFastTypeStore
 HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode.

From Huma Require Import HumaDutLoadAddress HumaDutSeqCompare HumaDutNpcNextIndirect
 HumaDutPipelineOperandDecode HumaDutPipelineOperandReference HumaDutPipelineOperandUse
 HumaDutStqDataVersion HumaDutAddMove HumaDutPipelineLoadVirtual HumaDutPipelineLoadImm.
From Huma Require Import HumaDutPipelineDataLoad HumaDutPipelineDataExact
 HumaDutPipelineFetchExact HumaDutWalkNextMode HumaDutWalkNextGate HumaDutReadRoute
 HumaDutLoadCore HumaDutNpcNextStep HumaDutPipelineLoadEffective HumaDutStqProtocol
 HumaDutStqStaReference HumaDutNpcDeepStaTlbDispRef HumaDutNpcDeepStaTlbDispDecode.
Module PipelineDataEffective.
Lemma store x : StqProtocol.stores (LoadHistory.key x)=true -> PipelineOperandDecode.uses x false.
Proof.
 intro K. apply PipelineOperandUse.store; [exact (StqFastTypeStore.store_opcode _ K)|].
 change (LoadHistory.funct3 x<3). rewrite <-StqStaReference.key_funct.
 unfold StqProtocol.stores in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [<-|[<-| <-]];reflexivity.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Definition address := (StqDataVersion.fetch s (AddMove.version old j i x) +
 (if LoadHistory.loads (LoadHistory.key x) then NpcNextIndirect.immediate x
  else NpcDeepStaTlbDispDecode.displacement x)) mod 2^32.
Theorem memory : LoadLogic.flag st 209290=true -> LoadAddress.va st=address.
Proof.
 intro W.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj1 (LoadDecode.decode_paths d st H Act))) as R.
 rewrite R in W. apply andb_true_iff in W as [Acc Mem]. apply orb_true_iff in Mem.
 assert (Instr:word st 209152=x).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y. rewrite Acc in Y.
   rewrite Y. exact (PipelineStoreMasks.raw _ _ _ _ L E N). }
 assert (Ld:LoadDecode.load st=LoadHistory.loads (LoadHistory.key x)).
 { unfold LoadDecode.load,LoadLogic.hit. rewrite LoadHistory.canonical,Instr. reflexivity. }
 assert (St:LoadDecode.store st=StqProtocol.stores (LoadHistory.key x)).
 { unfold LoadDecode.store,LoadLogic.hit. rewrite LoadHistory.canonical,Instr. reflexivity. }
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M U]. fold i x in U.
 assert (Use:PipelineOperandDecode.uses (Sequential.fetch env s j i) false).
 { rewrite <-U. destruct Mem as [B|B].
   - apply store. rewrite <-St. exact B.
   - apply PipelineLoadEffective.uses. rewrite <-Ld. exact B. }
 pose proof (PipelineOperandReference.operand _ _ _ _ L E Acc M false Use) as P.
 change (SeqCompare.a st=StqDataVersion.fetch s (AddMove.version old j i (Sequential.fetch env s j i))) in P.
 rewrite <-U in P. unfold address. rewrite <-Ld. destruct Mem as [B|B].
 - rewrite (LoadDecode.exclusive _ B),(StqStaReference.effective d st H Act Acc B).
   unfold StqStaReference.sum. rewrite P,(NpcDeepStaTlbDispRef.bus d st H Act Acc B),Instr;[reflexivity|].
   rewrite Instr. apply StqFastTypeStore.store_opcode. rewrite <-St. exact B.
 - rewrite B,(PipelineDataLoad.route d st H Act Acc B),(NpcNextStep.add_reg d st H),P,
     (PipelineDataLoad.bus d st H Act Acc B),Instr. reflexivity.
Qed.
Theorem effective : WalkGate.ask_d st=true -> LoadAddress.va st=address.
Proof. intro W. exact (memory (proj1 (proj1 (andb_true_iff _ _) W))). Qed.
Theorem exact:WalkMode.records old st i <->
 (WalkGate.ask_d st=true -> PipelineDataExact.report old i address) /\ PipelineFetchExact.records old st i.
Proof.
 pose proof (PipelineDataExact.exact _ _ _ _ L E) as X. fold old st i in X. rewrite X. split; intros [A F];split;try exact F;intro B;specialize (A B).
 - rewrite (effective B) in A; exact A.
 - rewrite (effective B); exact A.
Qed.
End Report.
End PipelineDataEffective.
