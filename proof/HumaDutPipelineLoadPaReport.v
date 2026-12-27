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

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutExLoadAgIssue
 HumaDutExLoadLast HumaDutExLoadRetire HumaDutPipelineLoadPhysical HumaDutPipelineStorePhysical
 HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaSelect
 HumaDutWbRobRetained.
Module PipelineLoadPaReport.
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

Definition issued :=
 let q:=ExLoadRetire.robno old i in
 exists k b n a p, ExLoadLast.final s j q k b /\
 let u:=ExLoadAgIssue.slot (fst(s k)) b in
 ExLoadAgHistory.paired s k u n a /\
 snd (ExLoadAgFinal.source s a u)=LoadHistory.funct3 (LoadHistory.key x) /\
 PipelineLoadPaHistory.last s u a k p /\
 PipelineLoadPaSelect.addr (fst(s p)) u=PipelineStorePhysical.compose old i (PipelineLoadEffective.address env s j).
Theorem origin : issued -> PipelineLoadPayload.origin env s j.
Proof.
 intros (k&b&n&a&p&F0&A&T&Y&D).
 apply (PipelineLoadPayload.issued _ _ _ _ L K).
 exists k,b,n,a. split;[exact F0|]. split;[|exact (conj A T)].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct F0;lia)) as P.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 F0))) as [Q _].
 pose proof (PipelineLoadPaHistory.latest _ _ _ _ _ _ _ _ P Q A Y) as V.
 rewrite (PipelineLoadPhysical.address _ _ _ _ L E N F I K S0).
 exact (eq_trans (f_equal (@snd Z Z) V) D).
Qed.
Theorem ports : issued -> forall m,In m [17;19;20]%nat -> PhysicalEvent.passes st m.
Proof. intro V. exact (PipelineLoadPayload.read _ _ _ _ L E N F I K S0 (origin V)). Qed.
End Report.
End PipelineLoadPaReport.
