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
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPipelineLoadEffective HumaDutExLoadLast
 HumaDutExLoadTree HumaDutExLoadReplay HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadValue HumaDutPipelineLoadWordBank HumaDutPipelineLoadWordRoute
 HumaDutExLoadAgIssue HumaDutWbRobRetained HumaDutLdOwnerRead HumaDutGprCommit HumaDutCsrEvent.
Module PipelineLoadWord.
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
Definition decoded k q:=PipelineLoadExtract.extract op (PipelineLoadExtract.lane
 (PipelineLoadWordBank.read (fst(s k)) q) va).
Definition writes k q:=bitSlice x 7 12<>0 -> ExLoadReplay.read s j i=decoded k q.
Hypothesis Safe:PipelineLoadReport.safe env s j.
Variables (k:nat) (b:ExLoadTree.payload).
Let q:=ExLoadAgIssue.slot (fst(s k)) b.
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Theorem selected:0<=q<64 /\ LdOwnerRead.index (fst(s k)) q=ExLoadRetire.robno old i /\
 PipelineLoadWrite.data st op=Some (decoded k q).
Proof.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 T))) as [Q D].
 split;[exact Q|]. split;[exact D|].
 unfold st,op,x,i. rewrite (PipelineLoadValue.payload _ _ _ _ L E N F I K Safe k b T).
 unfold PipelineLoadValue.result. rewrite (proj2 (PipelineLoadWordRoute.issued _ _ _ _ _ _ P (proj1 (proj2 T)))).
 reflexivity.
Qed.
Lemma replay:PipelineLoadWrite.value env s j <-> writes k q.
Proof.
 unfold PipelineLoadWrite.value,writes. fold st i x op.
 rewrite (proj2 (proj2 selected)). split;intros A B;specialize (A B);congruence.
Qed.
Theorem commit:GprCommit.contract s j i <-> writes k q.
Proof. unfold i. rewrite (PipelineLoadWrite.commit _ _ _ _ L E N F I K Safe). exact replay. Qed.
Theorem registers: writes k q -> forall n,(67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros W n B. exact (PipelineLoadWrite.registers _ _ _ _ L E N F I K Safe n B (fun _=>proj2 replay W)).
Qed.
End Report.
End PipelineLoadWord.
