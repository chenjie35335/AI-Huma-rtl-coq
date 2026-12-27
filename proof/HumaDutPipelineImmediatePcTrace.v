From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchExtract.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutGprIqLayout HumaDutGprOpIqPacket HumaDutGprOpIqRoute.

From Huma Require Import HumaDutPipelineImmediatePcFf.
From Huma Require Import HumaDutPipelineImmediatePcIq HumaDutPipelineImmediatePcPort
 HumaDutNpcDeepIndex HumaDutGprIqGrant HumaDutGprOpIqTree HumaDutMatchPipeEdge.
Module PipelineImmediatePcTrace.
Import MatchExtract GprOpIqTree PipelineImmediatePcFf PipelineImmediatePcPort MatchDecodeBus.
Lemma positions m : (m<8)%nat ->
 seek (GprOpIqTree.bus m) 134 6=Some (rkey m+2,0) /\ seek (GprOpIqTree.bus m) 131 3=Some (rkey m+4,0).
Proof. intro M. do 8 (destruct m;[split;reflexivity|]);lia. Qed.
Lemma trace init env s t m k u :
 DutTrace.legal init env s k ->
 (forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m k (GprIqLayout.arg u) -> (m<8)%nat ->
 let z:=word (fst(s t)) (in_key m) in
 NpcDeepIndex.addr (issue u) (fst(s k)) 6=cut z 118 6 /\
 NpcDeepIndex.addr (issue u) (fst(s k)) 3=cut z 115 3.
Proof.
 intros L P A M z.
 destruct (PipelineImmediatePcIq.traced _ _ _ _ _ _ _ L P (GprIqGrant.select _ _ _ _ _ _ _ L A)) as (p&O&D).
 destruct A as (i&l&h&[T _]&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ M O) in D.
 destruct (positions _ M) as [Q R]. pose proof (proj1 (wires _ M)) as W.
 pose proof (well_bus _ M) as B.
 pose proof (D Ftq) as F1. pose proof (D Lane) as F2.
 cbn [start width] in F1,F2. rewrite GprOpIqPacket.high in F1,F2 by lia.
 pose proof (MatchPipeEdge.rename _ _ _ _ _ U M) as V.
 change ((cut (word (fst (s (S t))) (rkey m)) 0 32,cut (word (fst (s (S t))) (rkey m+2)) 0 6,cut (word (fst (s (S t))) (rkey m+4)) 0 3)=
   (cut z 180 32,cut z 118 6,cut z 115 3)) in V.
 injection V as _ G J.
 split.
 - rewrite <-G. exact (eq_trans F1 (extract _ _ 134 6 _ _ B ltac:(lia) ltac:(lia) ltac:(lia) Q)).
 - rewrite <-J. exact (eq_trans F2 (extract _ _ 131 3 _ _ B ltac:(lia) ltac:(lia) ltac:(lia) R)).
Qed.
End PipelineImmediatePcTrace.
