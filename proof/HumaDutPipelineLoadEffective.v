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
Module PipelineLoadEffective.
Lemma uses x: LoadHistory.loads (LoadHistory.key x)=true -> PipelineOperandDecode.uses x false.
Proof.
 intro K. pose proof (StqFastTypeStore.load_opcode _ K) as Z.
 assert (O:LoadHistory.opcode x=3).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.div_1_r. exact Z. }
 assert (R:bitSlice x 12 15<>3 /\ bitSlice x 12 15<6).
 { unfold LoadHistory.key,LoadHistory.funct3 in K. rewrite O in K.
   pose proof (bitSlice_bounds 12 15 x) as T. change (0<=bitSlice x 12 15<8) in T.
   remember (bitSlice x 12 15) as f.
   assert (f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7)
     as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];try lia;try discriminate. }
 exact (PipelineOperandUse.load _ Z (proj1 R) (proj2 R)).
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
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis S0:PipelineLoadReport.safe env s j.

Definition address := (StqDataVersion.fetch s (AddMove.version old j i x) + NpcNextIndirect.immediate x) mod 2^32.
Theorem effective : LoadAddress.va st=word st 212477 /\ LoadAddress.va st=address.
Proof.
 destruct S0 as (Y&A&D).
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K Y A D)) as Z.
 fold st in Z.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[exact (PipelineLoadVirtual.route _ _ H Act Z)|].
 unfold st. rewrite (PipelineLoadVirtual.sum _ _ H Act Z), (PipelineLoadImm.bus _ _ H Act Z). fold st.
 unfold LoadDecode.enabled in Z. apply andb_true_iff in Z as [Acc _].
 apply andb_true_iff in Acc as [Acc _].
 assert (Instr:x=word st 209152).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as W. fold st i in W. rewrite Acc in W.
   unfold st,i in W. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W. exact (eq_sym W). }
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M U]. fold i x in U.
 pose proof (PipelineOperandReference.operand _ _ _ _ L E Acc M false
  (uses _ (eq_ind _ (fun a=>LoadHistory.loads (LoadHistory.key a)=true) K _ U))) as P.
 change (SeqCompare.a st=StqDataVersion.fetch s (AddMove.version old j i (Sequential.fetch env s j i))) in P.
 rewrite <-U in P. rewrite P,<-Instr. reflexivity.
Qed.
End Report.
End PipelineLoadEffective.
