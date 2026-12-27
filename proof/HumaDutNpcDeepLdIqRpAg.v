From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
From Huma Require Import HumaDutLoadAddress.

Import StqWrite.

Import LoadLogic.

Import StqUpdate.

From Huma Require Import HumaDutExLoadArray.

From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.

From Huma Require Import HumaDutExLoadAgPins.
Import ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutExLoadAgUpdate HumaDutExLoadAgPath.
From Huma Require Import HumaDutPipelineAgSeen HumaDutPipelineAgPacket HumaDutPipelineL1Unique HumaDutExLoadAgSelect.
Module NpcDeepLdIqRpAg.
Import ExLoadAgPath ExLoadAgUpdate ExLoadAgSelect.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma any u p :
 drives p 1 (VExprUniOp VUniOr (bits4 u)) ->
 member (row_at cells) (hit (s0 u)) 1 -> member (row_at cells) (hit (s1 u)) 1 ->
 member (row_at cells) (hit (s2 u)) 1 -> member (row_at cells) (hit (s3 u)) 1 ->
 flag_of st p =
 (win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u)).
Proof.
 intros T A B C D. apply (StqWrite.flagbit _ _ H) in A,B,C,D.
 assert (R: PhysicalGuard.read d st (id p)
    (win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u))).
 { apply (compute _ _ H _ _ _ _ _ _ T).
   assert (as_good:forall p b,PhysicalGuard.read d st (id p) b -> good d st 1 (ref p) (Z.b2z b)).
   { intros t b X. split;[destruct b;cbn;lia|exact X]. }
   pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia)
     (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (as_good _ _ A) (as_good _ _ B))
     (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (as_good _ _ C) (as_good _ _ D))) as [_ V].
   unfold ev,RV.resize,RV.cast,bits4. cbn [evalExpr].
   unfold ev in V. cbv [Z.add Pos.add Pos.add_carry] in V. rewrite V.
   unfold win. destruct (flag_of st (hit (s0 u))), (flag_of st (hit (s1 u))),
    (flag_of st (hit (s2 u))), (flag_of st (hit (s3 u)));reflexivity. }
 pose proof (Stq.result _ _ H _ _ _ _ T R) as U.
 unfold flag_of,flag at 1. rewrite U.
 destruct (_ || _ || _ || _);reflexivity.
Qed.
Theorem accepted i:(i<4)%nat -> PipelineL1Unique.ag st i ->
 let q:=PipelineL1Unique.at_ag st i in 0<=q<64 /\ ExLoadAgUpdate.accepted st q=true.
Proof.
 intros I G. destruct (PipelineAgSeen.any _ _ H i I G) as (q&Q&W).
 destruct (PipelineAgPacket.selected _ _ _ _ H Q I W) as [[A B] C].
 rewrite (PipelineAgPacket.position_at _ _ I) in B. rewrite B. split;[exact Q|].
 destruct (ExLoadAgPath.verified _ Q) as (J&T&A1&C1&D1&E1).
 unfold ExLoadAgUpdate.accepted. rewrite (any _ _ T (proj1 (proj2 A1)) (proj1 (proj2 C1))
     (proj1 (proj2 D1)) (proj1 (proj2 E1))).
 rewrite !orb_true_iff. destruct i as [|[|[|[|i]]]];[right|left;right|left;left;right|left;left;left|lia];exact W.
Qed.
End Run.
End NpcDeepLdIqRpAg.
