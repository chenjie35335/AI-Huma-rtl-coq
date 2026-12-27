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

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchHold.

From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount.

From Huma Require Import HumaDutFrontContext HumaDutFrontStage HumaDutFrontCarry
 HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld
 HumaDutWbRobRetained.
Module FrontCarryValid.
Import MatchFront FrontContext FrontCount.
Lemma held d st : observed d st -> MatchHold.ready st=false -> clear st=false.
Proof.
 intros H R. pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H 158741 57 316
   158740 260323 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158740 14 104 ltac:(vm_compute;auto)) (clearing _ _ H))) as E.
 change (flag st 158741=flag st 158740 || clear st) in E.
 unfold MatchHold.ready in R. rewrite R in E. exact (proj2 (proj1 (orb_false_iff _ _) (eq_sym E))).
Qed.
Lemma accepted d st : observed d st -> flag st 158776=true ->
 flag st 158769=false -> clear st=false /\ size st<>0.
Proof.
 intros H V D.
 pose proof (RobGrant.logical_not _ _ H 158772 14 105 260323 _ ltac:(vm_compute;reflexivity)
   (clearing _ _ H)) as C.
 pose proof (CsrIrq.land _ _ H 158773 96 131 158741 158772 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158741 57 316 ltac:(vm_compute;auto)) C) as R.
 pose proof (RobGrant.logical_not _ _ H 158774 64 55 173303 _ ltac:(vm_compute;reflexivity)
   (FrontCount.empty _ _ H)) as F.
 pose proof (CsrIrq.land _ _ H 158775 105 628 158773 158774 _ _ ltac:(vm_compute;reflexivity) R F) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H 158776 124 292 158775 158769 _ _
   ltac:(vm_compute;reflexivity) G (tap_bit _ _ H 158769 122 240 ltac:(vm_compute;auto)))) as Y.
 change (flag st 158776=(flag st 158741 && negb (clear st) && negb (size st=?0) || flag st 158769)) in Y.
 rewrite Y,D,orb_false_r,!andb_true_iff,!negb_true_iff,Z.eqb_neq in V. tauto.
Qed.
Theorem sent init env s j k l : DutTrace.legal init env s j -> (0<k)%nat ->
 0<=l<8 -> allocation env s j=Sent k -> NpcDeepJalIqHeld.valid (cycle s j) l ->
 context (cycle s j)=context (cycle s k).
Proof.
 intros L K B A V.
 destruct (FrontStage.locate _ _ _ _ A) as [a W].
 pose proof (NpcDeepJalIqFirst.fresh_at _ _ _ _ _ _ _ L B W V) as F.
 rewrite (FrontStage.replay _ _ _ _ _ _ (fun r=>context (cycle s r)) L W).
 2:{ intros r P [Y R]. destruct (Frame.at_edge _ _ _ _ P) as [d H].
     exact (FrontCarry.step _ _ _ _ P Y (held _ _ H R)). }
 destruct W as (J&R&T&_). pose proof (MatchFront.bound _ _ _ T) as Time.
 destruct a;[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ _ L J) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 unfold transfer in T. cbv zeta in T. destruct (flag _ 158769) eqn:D.
 - now injection T as ->.
 - destruct (accepted _ _ H (proj1 (NpcDeepJalIqTruncate.delivered_bit _ _ H _ B F)) D) as [C N].
   exact (FrontCarry.head_at _ _ _ _ _ P C N T).
Qed.
End FrontCarryValid.
