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
 HumaDutWbRobNonzero HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutRobDonePhysical
 HumaDutPriority.
From Huma Require Import HumaDutPipelineLinkLiteral HumaDutMatchExtract HumaDutCsrPathFlow
 HumaDutLoadCore HumaDutReadZero HumaDutGprOpFlow.
From Huma Require Import HumaDutPipelineLinkInputs HumaDutPipelineDestination HumaDutPipelineJump
 HumaDutMatchReplay HumaDutStqWrite HumaDutWbRobOrdinary HumaDutGprOpSource HumaDutMatchPipeEdge
 HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLinkWidth.
Module PipelineLinkGrant.
Lemma wiring m : (m<8)%nat ->
 MatchPipeEdge.r_ff 1 (ReadZero.id (PipelineLinkLiteral.compact m)) m 0.
Proof. intro I. do 8 (destruct m;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Theorem issued init env s j t m q u :
 DutTrace.legal init env s (S j) -> let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) (fst(s j)) i -> StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap (fst(s j))=false -> PipelineJump.legal (MatchReplay.dispatched s j i) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 (q<=j)%nat -> (u<6)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 MatchExtract.cut (word (fst(s q)) (GprIqLayout.arg u)) 75 32=4 /\
 word (fst(s q)) (PipelineImmediateLatch.insn_pc u)=Capture.prior (fst(s j)) i HumaDutSlotsBank0.pc pc_in.
Proof.
 intros L i E N T J A Q U G.
 destruct (PipelineDestination.jump_kind _ _ _ _ L E N T J t m A) as [Src K].
 refine (PipelineLinkInputs.issued _ _ _ _ t m q u L E N Src A Q U G _ _).
 - pose proof (proj1 (proj1 A)) as R.
   destruct (DutEdge.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d [H W]].
   pose proof (GprOpSource.pin _ _ _ _ GprOpFlow.Kind H W (proj1 (proj1 (proj2 A)))) as X.
   change (word (fst(s(S t))) (CsrPathFlow.ren CsrPathFlow.Kind m)=StqWrite.cut (WbRobOrdinary.packet s t m) 109 5) in X.
   rewrite X. exact K.
 - pose proof (proj1 (proj1 A)) as R.
   destruct (DutEdge.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d [H W]].
   pose proof (Capture.capture _ _ _ H W _ _ _ (wiring m (proj1 (proj1 (proj2 A))))) as X.
   change (word (fst(s(S t))) (ReadZero.id (PipelineLinkLiteral.compact m))=StqWrite.cut (WbRobOrdinary.packet s t m) 0 1) in X.
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as Active.
   pose proof (PipelineLinkWidth.fixed _ _ _ _ _ _ L Src Active A) as C.
   unfold LoadLogic.flag. now rewrite X,C.
Qed.
End PipelineLinkGrant.
