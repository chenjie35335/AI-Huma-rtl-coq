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

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.

From Huma Require Import HumaDutPipelineImmediateLatch HumaDutGprIqLayout HumaDutGprIqGrant
 HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutGprOrigin HumaDutPipelineDelivery
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical HumaDutPriority.
From Huma Require Import HumaDutPipelineImmediatePc HumaDutPipelineLinkLiteral
 HumaDutPipelineLinkPacket HumaDutFrame HumaDutMatchExtract HumaDutCsrPathIq HumaDutCsrPathFlow
 HumaDutLoadCore HumaDutReadZero.
Module PipelineLinkInputs.
Theorem issued init env s j t m q u :
 DutTrace.legal init env s (S j) -> let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) (fst(s j)) i -> StqFastTypeQNoA.rv32im s j ->
 GprOrigin.source s j i<>0 ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 (q<=j)%nat -> (u<6)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (word (fst(s(S t))) (CsrPathFlow.ren CsrPathFlow.Kind m)=1 \/ word (fst(s(S t))) (CsrPathFlow.ren CsrPathFlow.Kind m)=2) ->
 LoadLogic.flag (fst(s(S t))) (ReadZero.id (PipelineLinkLiteral.compact m))=false ->
 MatchExtract.cut (word (fst(s q)) (GprIqLayout.arg u)) 75 32=4 /\
 word (fst(s q)) (PipelineImmediateLatch.insn_pc u)=Capture.prior (fst(s j)) i HumaDutSlotsBank0.pc pc_in.
Proof.
 intros L i E N X A Q U G O R. split;[|exact (PipelineImmediatePc.same _ _ _ _ _ _ _ _ L E N X A Q U G)].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E N A))) as Win.
 pose proof (WbRobRetained.prefix _ _ _ _ q K Q) as Kq.
 pose proof (CsrPathIq.traced init env s t m q (GprIqLayout.arg u) Kq
   (fun v (V:(S t<=v<q)%nat)=>WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ v K ltac:(lia))
     (proj1 (Win v ltac:(lia)))) (GprIqGrant.select _ _ _ _ _ _ _ Kq G)) as Arr.
 destruct G as (g&l&h&[T _]&_).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) K ltac:(lia))) as [e J].
 exact (PipelineLinkPacket.literal _ _ _ _ J (proj1 (proj1 (proj2 A))) O R Arr).
Qed.
End PipelineLinkInputs.
