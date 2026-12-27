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

From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadChecker
 HumaDutPipelineConsumer HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineGprReverse HumaDutGprData HumaDutWalkTrace
 HumaDutOrdinaryEntry HumaDutLdEnable HumaDutCsrIrq HumaDutEdgeRetire.
Module PipelineLoadRecords.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Lemma bridge : PipelineLoadReport.safe env s j ->
 (WalkTrace.contract st i <-> WalkMode.records old st i).
Proof.
 intro A. pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as B.
 unfold LdEnable.trap in B. apply orb_false_iff in B as [T _].
 exact (PipelineZicsrWalk.bridge _ _ _ _ L E
   (proj1 (NormalBank.details _ _ _ (PipelineLoadCsr.common _ _ _ _ L E N F I K A))) T).
Qed.

Lemma necessary : PhysicalChecker.checked st ->
 PipelineLoadChecker.ready env s j /\ WalkMode.records old st i /\ GprData.needs s j i.
Proof.
 intro C.
 pose proof (PipelineLoadChecker.necessary _ _ _ _ L E N F I K C) as R.
 assert (P:forall n,(n<71)%nat -> PhysicalEvent.passes st n).
 { intros n B. apply Forall_forall. intros p D.
   apply (proj1 (Forall_forall _ _) C p). apply in_concat.
   exists (nth n checker_ports []). split;[apply nth_In;exact B|exact D]. }
 split;[exact R|]. split.
 - exact (proj1 (bridge (proj1 R)) (PipelineWalkContract.reverse _ _ _ _ L
   (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) (fun n B=>P n ltac:(lia)))).
 - exact (PipelineGprReverse.needs _ _ _ _ L E (P 69%nat ltac:(lia))).
Qed.

Lemma collect : PipelineLoadChecker.ready env s j -> WalkMode.records old st i ->
 PipelineLoadWindow.inputs env s j -> GprData.needs s j i -> PhysicalChecker.checked st.
Proof.
 intros [S0 M] W A G. apply PhysicalChecker.collect. intros n B.
 destruct (le_dec 69 n) as [Hi|Hi].
 { exact (GprData.on_trace _ _ _ _ n L ltac:(lia) (fun _=>G)). }
 destruct (le_dec 2 n) as [Lo|Lo];[destruct (le_dec n 11) as [Mid|Mid]|].
 - exact (WalkTrace.check _ _ _ _ L (proj2 (bridge S0) W) n ltac:(lia)).
 - exact (PipelineLoadChecker.port _ _ _ _ L E N F I K n B S0 (fun _=>M)
     ltac:(intro;lia) (fun _=>PipelineLoadWindow.origin _ _ _ _ L E N0 F I K S0 A) ltac:(intro;lia)).
 - exact (PipelineLoadChecker.port _ _ _ _ L E N F I K n B S0 (fun _=>M)
     ltac:(intro;lia) ltac:(intro;lia) ltac:(intro;lia)).
Qed.

Lemma data : PipelineLoadReport.safe env s j -> PipelineLoadWindow.inputs env s j ->
 PipelineLoadBoundary.supplied env s j -> GprData.needs s j i.
Proof.
 intros S0 A U. exact (PipelineGprReverse.needs _ _ _ _ L E
   (PipelineLoadWrite.registers _ _ _ _ L E N F I K S0 69%nat ltac:(lia)
    (fun _=>PipelineLoadBoundary.payload _ _ _ _ L E N0 F I K S0 A U))).
Qed.

Theorem classify :
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j /\
     WalkMode.records old st i /\ GprData.needs s j i) \/
 PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j.
Proof.
 destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [X|X].
 - right. exact (PipelineConsumer.load _ _ _ K X).
 - left. split;[exact necessary|]. intros (R&W&G).
   exact (collect R W (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K (proj1 R) X) G).
Qed.

Theorem supplied : (PipelineLoadReport.safe env s j -> PipelineLoadBoundary.supplied env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j /\ WalkMode.records old st i) \/
 PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j.
Proof.
 intro U. destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [X|X].
 - right. exact (PipelineConsumer.load _ _ _ K X).
 - left. split.
   + intro C. destruct (necessary C) as (R&W&_). exact (conj R W).
   + intros [R W]. pose proof (proj1 R) as S0.
     pose proof (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K S0 X) as A.
     exact (collect R W A (data S0 A (U S0))).
Qed.
End Report.
End PipelineLoadRecords.
