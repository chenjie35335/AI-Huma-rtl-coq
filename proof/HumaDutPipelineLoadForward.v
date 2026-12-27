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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadReport.

From Huma Require Import HumaDutPipelineLoadExtract HumaDutPipelineLoadEffective HumaDutExLoadLast
 HumaDutExLoadReplay HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadWordBank HumaDutExLoadAgIssue HumaDutGprCommit.
From Huma Require Import HumaDutPipelineLoadWord HumaDutPipelineLoadRealign HumaDutLoadDecode HumaDutLoadCore HumaDutLoadFetch HumaDutPipelineLoadPorts HumaDutPipelineStoreMasks HumaDutEdgeRetire HumaDutFaultData.
Module PipelineLoadForward.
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

Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Hypothesis Safe:PipelineLoadReport.safe env s j.
Lemma aligned z:PipelineLoadExtract.extract op
 (PipelineLoadExtract.lane (PipelineLoadRealign.position z va) va)=PipelineLoadExtract.extract op (z mod 2^32).
Proof.
 apply (PipelineLoadRealign.aligned _ _ _ K).
 all:pose proof (proj2 (PipelineLoadEffective.effective _ _ _ _ L E N F I K Safe)) as V;
 fold st va in V;rewrite <-V.
 all:destruct Safe as (Y&A&D);
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act;
 pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K Y A D)) as Z;
 fold st in Z;unfold LoadDecode.enabled in Z;apply andb_true_iff in Z as [Acc _];
 apply andb_true_iff in Acc as [Acc _];
 assert (Instr:x=word st 209152) by
 (pose proof (LoadFetch.fetch _ _ _ _ L Act) as W;fold st i in W;rewrite Acc in W;
   unfold st,i in W;rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W;exact (eq_sym W)).
 all: assert (B:LoadDecode.raw_size st=LoadHistory.bits op) by
 (unfold LoadDecode.raw_size,LoadDecode.size,LoadLogic.hit;rewrite LoadHistory.canonical,<-Instr;fold op;
 change (LoadHistory.loads op=true) in K;unfold LoadHistory.loads in K;rewrite !orb_true_iff,!Z.eqb_eq in K;
 clearbody op;destruct K as [<-|[<-|[<-|[<-| <-]]]];reflexivity).
 all:unfold FaultData.aligned in A;fold st in A;rewrite B in A;tauto.
Qed.
Theorem commit k b z:
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadWordBank.read (fst(s k)) q=PipelineLoadRealign.position z va ->
 (GprCommit.contract s j i <-> (bitSlice x 7 12<>0 -> ExLoadReplay.read s j i=PipelineLoadExtract.extract op (z mod 2^32))).
Proof.
 intros T q R. unfold i. rewrite (PipelineLoadWord.commit _ _ _ _ L E N F I K Safe _ _ T).
 unfold PipelineLoadWord.writes,PipelineLoadWord.decoded. fold i x op q va. rewrite R,aligned. reflexivity.
Qed.
End Report.
End PipelineLoadForward.
