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

From Huma Require Import HumaDutWbRobRetained HumaDutCapture.

From Huma Require Import HumaDutRobDonePhysical HumaDutStq.

From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.

From Huma Require Import HumaDutNpcDeepIndex HumaDutNpcDeepPorts HumaDutNpcDeepStable
 HumaDutPclenRead HumaDutMatchFtqRead.
From Huma Require Import HumaDutPipelineImmediatePcOrigin HumaDutPipelineImmediatePcTrace
 HumaDutPipelineImmediatePcPort HumaDutPipelineImmediateLatch HumaDutGprIqLayout HumaDutGprIqGrant
 HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutGprOrigin HumaDutPipelineDelivery HumaDutFrontRetired
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical HumaDutPriority.
Module PipelineImmediatePc.
Import NpcDeepPorts NpcDeepStable MatchFtqRead PipelineImmediatePcPort.
Theorem same init env s j t m q u :
 DutTrace.legal init env s (S j) -> let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) (fst(s j)) i -> StqFastTypeQNoA.rv32im s j ->
 GprOrigin.source s j i<>0 ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 (q<=j)%nat -> (u<6)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 word (fst(s q)) (PipelineImmediateLatch.insn_pc u)=Capture.prior (fst(s j)) i HumaDutSlotsBank0.pc pc_in.
Proof.
 intros L i E N X A Q U G.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ K N)) as R.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 destruct (PipelineImmediatePcOrigin.address _ _ _ _ i t m K I X R A) as (Q1&Q2&Ret).
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E N A))) as Win.
 pose proof (WbRobRetained.prefix _ _ _ _ q K Q) as Kq.
 destruct (PipelineImmediatePcTrace.trace _ _ _ _ _ _ _ Kq
   (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ v K ltac:(lia))
     (proj1 (Win v ltac:(lia)))) G (proj1 (proj1 (proj2 A)))) as [Y Z].
 destruct (Stq.on_trace _ _ _ _ K) as [d [H D]].
 destruct (Stq.on_trace _ _ _ _ Kq) as [g [B V]].
 destruct (PclenRead.read d _ i H D I) as (F&O&_).
 destruct G as (g0&l&h&[T _]&_).
 destruct (unchanged _ _ _ _ _ _ _ K Q F O (fun v J=>Ret v ltac:(lia))) as [P _].
 rewrite (issuing _ _ _ B V U),(retiring _ _ _ H D I).
 change (entry (fst(s q)) (NpcDeepIndex.addr (issue u) (fst(s q)) 6)
    (NpcDeepIndex.addr (issue u) (fst(s q)) 3)=entry (fst(s j)) (ftq (fst(s j)) i) (lane (fst(s j)) i)).
 rewrite Y,Z. refine (eq_trans (f_equal2 (entry (fst(s q))) Q1 Q2) (eq_sym P)).
Qed.
End PipelineImmediatePc.
