From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineL1Unique.
From Huma Require Import HumaDutPipelineAgSeen HumaDutPipelineAgPacket HumaDutNpcDeepLdSample
 HumaDutLdOwnerHistory HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqOrigin
 HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdKeep HumaDutStqFastTypeQPlain
 HumaDutPipelineL1Unique.
From Huma Require Import HumaDutNpcDeepLdPulse.
Module PipelineAgState.
Import NpcDeepLdPulse.
Import PipelineL1Unique PipelineAgPacket NpcDeepLdSample.
Theorem request init env s j i:DutTrace.legal init env s (S j) -> (i<4)%nat ->
 ag (fst(s(S j))) i -> let r:=lane i in let q:=at_ag (fst(s(S j))) i in
 0<=q<64 /\ DutTrace.signal (env j) reset_n_id 1 1 /\ iqfire (fst(s j)) r=true /\
 iqrow (fst(s j)) r=q /\ iqtag (fst(s j)) r=LdOwnerHistory.provenance s (S j) q.
Proof.
 intros L I G r. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineAgSeen.any _ _ H i I G) as (q&Q&W).
 destruct (PipelineAgPacket.selected _ _ _ _ H Q I W) as [[A B] C].
 pose proof (belongs _ I) as M.
 rewrite (position_at _ _ I) in B. rewrite B. split;[exact Q|].
 destruct (linked _ M) as [Y E]. unfold StqWrite.flag_of in A. rewrite Y in A.
 destruct (previous _ _ _ _ _ L E A) as [R P]. split;[exact R|].
 destruct (latched _ _ _ M (PrfEdge.running _ _ _ _ L R) P) as (T&U&F).
 split;[exact P|]. unfold r. rewrite <-T,<-U,<- (LdOwnerHistory.reconstructed _ _ _ _ _ L Q).
 exact (conj (eq_trans (position_at _ _ I) B) C).
Qed.
Theorem fresh init env s k i:DutTrace.legal init env s (S k) ->
 StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat -> (i<4)%nat ->
 ag (fst(s k)) i -> NpcDeepLdKeep.state (fst(s k)) (at_ag (fst(s k)) i)=1.
Proof.
 destruct k as [|j];[lia|]. intros L N K I G.
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (request _ _ _ _ _ D I G) as (Q&R&W).
 set (q:=at_ag (fst(s(S j))) i) in *.
 assert (A:NpcDeepLdArrival.request env s (S j) q) by (split;[exact R|exists (lane i);exact (conj (belongs _ I) W)]).
 destruct (NpcDeepLdIqOrigin.find _ _ _ _ _ D A) as (k&m&B&H).
 pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L (NpcDeepLdIqLsuBack.guards _ _ _ _ L N) (S j) ltac:(lia) _ Q A k m B H) as [_ X].
 exact (NpcDeepLdArmed.armed _ _ _ _ _ D Q X).
Qed.
End PipelineAgState.
