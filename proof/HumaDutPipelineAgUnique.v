From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqSingle HumaDutWbRobRetained.
Import Bus NpcDeepLdIqLayout WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.

From Huma Require Import HumaDutPipelineAgState HumaDutPipelineAgPacket HumaDutPipelineAgToken HumaDutPipelineAgTake HumaDutPipelineL1Unique HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLsuBack HumaDutStqFastTypeQPlain.
Module PipelineAgUnique.
Import NpcDeepLdIqOrigin PipelineL1Unique.
Theorem track init env s j i q:
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 (i<4)%nat -> ag (fst(s(S j))) i -> at_ag (fst(s(S j))) i=q ->
 exists h m row, LdOwnerHistory.latest s (S j) q=Some (S h) /\
 event env s (S j) q (S h) m /\ (row<64)%nat /\
 pick (fst(s(S h))) 1 (put row (number (fst(s(S h))) m))=1 /\
 pick (fst(s j)) 1 (take (3-i)%nat row)=1.
Proof.
 intros L0 N I0 G <-. pose proof (DutEdge.previous _ _ _ _ L0) as L.
 destruct (PipelineAgState.request _ _ _ _ _ L I0 G) as (Bound&R&F&Q&J).
 set (r:=PipelineAgPacket.lane i) in *. set (q:=at_ag (fst(s(S j))) i) in *.
 pose proof (PipelineAgPacket.belongs _ I0) as I.
 assert (Req:NpcDeepLdArrival.request env s (S j) q) by (split;[exact R|exists r;exact (conj I (conj F (conj Q J)))]).
 assert (K:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a&b&c&d&_&_&_&_&_&Z0&_). discriminate (Retire.unique _ _ _ _ _ R Z0). }
 destruct (PipelineAgToken.source _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K I F) as (h&p&row&IR&Put&Send&T&[P A]&Y&M).
 assert (B:(S(S h)<=j)%nat) by (destruct T as [x [[B _] _]];exact B).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqDispatch.recover _ _ _ H P A) as (m&D&O&U&Fire).
 destruct (decode _ _ _ _ _ H (proj1 D) O M) as [X Z0].

 assert (Ev:event env s (S j) q (S h) m).
 { unfold event. cbn [Nat.pred]. unfold number. rewrite <- U.
   split;[lia|]. exact (conj (conj D Fire) (conj (eq_trans (eq_sym X) Q) (conj (eq_trans (eq_sym Z0) J)
    (conj (conj P A) (conj T (conj Y R)))))). }
 pose proof (NpcDeepLdIqGuard.issued_once _ _ _ _ L0 (NpcDeepLdIqLsuBack.guards _ _ _ _ L0 N) (S j) ltac:(lia) _ Bound Req (S h) m ltac:(lia) Ev) as [E _].
 exists h,m,row. split;[exact E|]. split;[exact Ev|]. split;[exact IR|].
 unfold number. rewrite <- U,<- (PipelineAgPacket.number i I0). exact (conj Put Send).
Qed.
Theorem separated init env s k:DutTrace.legal init env s (S k) ->
 StqFastTypeQPlain.no_atomic s (S k) -> (0<k)%nat -> separate (fst(s k)).
Proof.
 destruct k as [|j];[lia|]. intros L N K i l I R Ne A B E.
 destruct (track _ _ _ _ _ _ L N I A E) as (t&m&r&F&(T&[D _]&_&W&[P _]&_)&X&C&M).
 destruct (track _ _ _ _ _ _ L N R B eq_refl) as (u&n&v&G&V&Y&Q&O).
 rewrite F in G. injection G as G. subst u. destruct V as (_&[D' _]&_&W'&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (NpcDeepLdIqUnique.one_slot _ _ _ _ H D D' (eq_trans W (eq_sym W'))) as Z0. subst n.
 assert (r=v).
 { destruct (Nat.lt_trichotomy r v) as [Z1|[Z1|Z1]];[|assumption|].
   - exfalso. exact (NpcDeepLdIqSingle.least _ _ _ _ H P Y Q _ Z1 C).
   - exfalso. exact (NpcDeepLdIqSingle.least _ _ _ _ H P X C _ Z1 Q). }
 subst v. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j L ltac:(lia))) as [g U].
 destruct (Nat.lt_trichotomy i l) as [Z1|[Z1|Z1]];[|contradiction|].
 - exact (PipelineAgTake.different _ _ U (3-l)%nat (3-i)%nat r ltac:(lia) X O M).
 - exact (PipelineAgTake.different _ _ U (3-i)%nat (3-l)%nat r ltac:(lia) X M O).
Qed.
End PipelineAgUnique.
