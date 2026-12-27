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
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutPipelineLoadCsr HumaDutPipelineLoadPayload HumaDutPipelineLoadWrite
 HumaDutChecker HumaDutWalkNextMode HumaDutRefinement.
Module PipelineLoadChecker.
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

Definition ready:=PipelineLoadReport.safe env s j /\ CsrPathExact.required env s j i.
Definition needs:=PipelineLoadPayload.origin env s j /\ PipelineLoadWrite.value env s j /\ FrontTranslation.memory env s j.
Lemma necessary:PhysicalChecker.checked st -> ready.
Proof.
 intro C. apply (proj1 (PipelineLoadCsr.priority _ _ _ _ L E N F I K)).
 intros n U. apply Forall_forall. intros p P.
 apply (proj1 (Forall_forall _ _) C p). apply in_concat.
 exists (nth n checker_ports []). split;[apply nth_In|exact P].
 change (n<71)%nat. unfold PipelineLoadCsr.ordinary in U. lia.
Qed.
Lemma walk n:PipelineLoadReport.safe env s j -> FrontTranslation.memory env s j ->
 (2<=n<=11)%nat -> PhysicalEvent.passes st n.
Proof.
 intros S0 W B. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L
   (or_intror (conj (or_intror R) W)))) as Tr.
 exact (WalkMode.on_event _ _ _ _ L E
   (proj1 (NormalBank.details _ _ _ (PipelineLoadCsr.common _ _ _ _ L E N F I K S0)))
   (fun _=>Refinement.translation_records _ _ _ _ L E Tr) n B).
Qed.
Theorem port n:(n<71)%nat -> PipelineLoadReport.safe env s j ->
 (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i) ->
 ((2<=n<=11)%nat -> FrontTranslation.memory env s j) ->
 ((19<=n<=20)%nat -> PipelineLoadPayload.origin env s j) ->
 ((69<=n)%nat -> PipelineLoadWrite.value env s j) ->
 PhysicalEvent.passes st n.
Proof.
 intros T S0 M A B C.
 destruct (le_dec 67 n) as [Y|Y].
 { exact (PipelineLoadWrite.registers _ _ _ _ L E N F I K S0 n ltac:(lia) C). }
 destruct (Nat.eq_dec n 19) as [->|D].
 { exact (PipelineLoadPayload.read _ _ _ _ L E N F I K S0 (B ltac:(lia)) 19%nat ltac:(cbn;auto)). }
 destruct (Nat.eq_dec n 20) as [->|R].
 { exact (PipelineLoadPayload.read _ _ _ _ L E N F I K S0 (B ltac:(lia)) 20%nat ltac:(cbn;auto)). }
 destruct (lt_dec n 2) as [J|J].
 { exact (PipelineLoadCsr.all _ _ _ _ L E N F I K n S0 (or_introl J) M). }
 destruct (le_dec n 11) as [X|X].
 - exact (walk n S0 (A ltac:(lia)) ltac:(lia)).
 - exact (PipelineLoadCsr.all _ _ _ _ L E N F I K n S0 ltac:(unfold PipelineLoadCsr.ordinary;lia) M).
Qed.
Theorem checker:(ready -> needs) -> (PhysicalChecker.checked st <-> ready).
Proof.
 intros Req. split;[exact necessary|]. intro W. destruct (Req W) as (A&B&C).
 destruct W as [S0 M]. apply PhysicalChecker.collect.
 intros n T. exact (port n T S0 (fun _=>M) (fun _=>C) (fun _=>A) (fun _=>B)).
Qed.
End Report.
End PipelineLoadChecker.
