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
From Huma Require Import HumaDutBus.
Import Bus.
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
From Huma Require Import HumaDutArbBus HumaDutExLoadAgUpdate HumaDutExLoadAgPath.
From Huma Require Import HumaDutExLoadAgSelect HumaDutPipelineAgSeen HumaDutPipelineLoadPaSource.
Module PipelineLoadPaAccept.
Import ExLoadAgPath ExLoadAgUpdate ExLoadAgSelect.
Local Opaque ExLoadAgPath.route.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma mask u p :
 drives p 1 (VExprUniOp VUniOr (bits4 u)) ->
 member (row_at cells) (hit (s0 u)) 1 -> member (row_at cells) (hit (s1 u)) 1 ->
 member (row_at cells) (hit (s2 u)) 1 -> member (row_at cells) (hit (s3 u)) 1 ->
 flag_of st p =
 win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u).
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
 destruct (_ || _ || _ || _);[reflexivity|reflexivity].
Qed.

Lemma signal q: 0<=q<64 ->
 let u:=route q in
 accepted st q = (win st (s0 u) || win st (s1 u) || win st (s2 u) || win st (s3 u)).
Proof.
 intros B u. pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 fold u in W. destruct W as (J&T&A&C&D&E).
 exact (mask u _ T (proj1 (proj2 A)) (proj1 (proj2 C)) (proj1 (proj2 D)) (proj1 (proj2 E))).
Qed.
Lemma accepted_lane i q:(i<4)%nat -> 0<=q<64 -> win st (PipelineAgSeen.member i q)=true ->
 accepted st q=true.
Proof.
 intros I Q Y. rewrite (signal _ Q). rewrite !orb_true_iff.
 destruct i as [|[|[|[|i]]]];try lia;unfold PipelineAgSeen.member in Y;tauto.
Qed.
End Run.
Definition va st q:=grab st (ExLoadAgPins.ag (ExLoadAgPins.route q)) 18 32.
Lemma field d st i x:observed d st -> good_src x -> ArbBus.field (fields x) 18 32 =
 Some (Some (Tap (PipelineLoadPaSource.lane i) 32 None (if Nat.eqb i 3 then 8 else 7)
 (nth i [778;972;1166;12] 0)%nat)) -> (i<4)%nat ->
 cut (ArbBus.val st (fields x)) 18 32=PipelineLoadPaSource.value st i.
Proof.
 intros H [X [U _]] K I.
 rewrite (ArbBus.slice _ _ _ 18 32 _ H X ltac:(lia) ltac:(lia) ltac:(lia) K). unfold PipelineLoadPaSource.value.
 rewrite (proj2 (Nat.ltb_lt i 4) I). reflexivity.
Qed.

Lemma stage d st q:observed d st -> 0<=q<64 -> accepted st q=true ->
 exists i,(i<4)%nat /\ win st (PipelineAgSeen.member i q)=true /\ va st q=PipelineLoadPaSource.value st i.
Proof.
 intros H B Ac.
 pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 set (u:=route q) in *. destruct W as (J & T & A & C & D & E).
 destruct srcs as (R0 & R1 & R2 & R3).
 pose proof (any d st H u _ T (proj1 (proj2 A)) (proj1 (proj2 C))
     (proj1 (proj2 D)) (proj1 (proj2 E)) Ac) as V.
 assert (Z: good d st 65 (RV.lit 65 0) 0) by (split;[lia|reflexivity]).
 destruct (emit d st H _ _ _ _ _ B R3 E Z) as [Y3 G3].
 destruct (emit d st H _ _ _ _ _ B R2 D Y3) as [Y2 G2].
 destruct (emit d st H _ _ _ _ _ B R1 C Y2) as [Y1 G1].
 destruct (emit d st H _ _ _ _ _ B R0 A Y1) as [Y0 G0].
 pose proof (Stq.result _ _ H _ _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))) (proj2 Y0)) as O.

 unfold va,grab. rewrite <-J,O.
 destruct (win st (s0 u)) eqn:S0.
 { exists 3%nat. split;[lia|]. split;[exact S0|]. exact (field _ _ 3 _ H R0 eq_refl ltac:(lia)). }
 destruct (win st (s1 u)) eqn:S1.
 { exists 2%nat. split;[lia|]. split;[exact S1|]. exact (field _ _ 2 _ H R1 eq_refl ltac:(lia)). }
 destruct (win st (s2 u)) eqn:S2.
 { exists 1%nat. split;[lia|]. split;[exact S2|]. exact (field _ _ 1 _ H R2 eq_refl ltac:(lia)). }
 destruct (win st (s3 u)) eqn:S3.
 { exists 0%nat. split;[lia|]. split;[exact S3|]. exact (field _ _ 0 _ H R3 eq_refl ltac:(lia)). }
 discriminate.
Qed.
End PipelineLoadPaAccept.
