From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScGrow HumaDutNpcDeepLdRotate HumaDutExLoadMaskCore.
From Huma Require Import HumaDutNpcDeepLdCuts.
From Huma Require Import HumaDutNpcDeepLdMask HumaDutNpcDeepLdIqRpBits HumaDutReadRoute
 HumaDutGuard HumaDutExDiv HumaDutNpcDeepStaTlbGo.
From Huma Require Import HumaDutPipelineStoreDrainPins HumaDutPack.
Module PipelineStoreDrainChoose.
Import ReadZero PipelineStoreDrainPins NpcDeepLdIqRpBits.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma allowed l: control l -> flag st (id (issue l))=true ->
 flag st (id (d0 l))=true /\ (flag st (id (two l))=true -> flag st (id (d1 l))=true).
Proof.
 intros (A&B&C&E&X&Z&I&G&V&R&D&N) U.
 assert (Neg:PhysicalGuard.read d st (id (inv l)) (negb (flag st (id (two l))))).
 { apply (compute _ _ H _ _ _ _ _ _ N).
   pose proof (tap_bit _ _ H _ _ _ C) as Y.
   unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in Y.
   rewrite Y. destruct (flag st (id (two l)));reflexivity. }
 pose proof (ExDiv.disj _ _ H _ _ _ _ _ D Neg (tap_bit _ _ H _ _ _ B)) as Or.
 pose proof (logical _ _ H _ _ _ _ _ R (tap_bit _ _ H _ _ _ A) Or) as Ready.
 pose proof (logical _ _ H _ _ _ _ _ V (tap_bit _ _ H _ _ _ X) Ready) as Valid.
 pose proof (logical _ _ H _ _ _ _ _ G Valid (tap_bit _ _ H _ _ _ Z)) as Grant.
 pose proof (logical _ _ H _ _ _ _ _ I Grant (tap_bit _ _ H _ _ _ E)) as Issue.
 rewrite (ReadRoute.bit_value _ _ _ _ Issue),!andb_true_iff in U.
 destruct U as [[[ _ [D0 U]] _] _]. split;[exact D0|]. intro T. rewrite T in U. exact U.
Qed.
Hypothesis V:routed d st.
Lemma skip p g a b : drives p 64 (VExprCond (op g) (op a) (op b)) ->
 input_at (id b) (page b) (idx b) -> atwidth g 1 -> atwidth a 64 ->
 flag st (id g)=true -> word st (id p)=word st (id a).
Proof.
 intros D I G A T. destruct (V _ _ _ I) as [v W].
 pose proof (tap_bit _ _ H _ _ _ G) as X. rewrite T in X.
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [Y Z].
 apply (ExLoadMux.write _ _ H p _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact Y|].
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in X. unfold rd in W,Z.
 rewrite X,W,Z. reflexivity.
Qed.
Variable q:Z.
Hypothesis Q:0<=q<64.
Definition clear x p:=word st (id x)=q -> flag st (id p)=false.
Lemma select l:control l -> connection l ->
 clear (x0 l) (d0 l) -> clear (x1 l) (d1 l) ->
 (id (prev l)<>0 -> bit_at st q (prev l)=false) -> bit_at st q (sink l)=false.
Proof.
 intros C (A&B&M&N&U&D&F&X&Y&Z) G K P.
 pose proof C as (_&_&W&_&_&_&I&_).
 assert (Old:sample d st q (high l) false).
 { unfold high. destruct (id (prev l)=?0) eqn:T.
   - exact (empty d st q).
   - rewrite <- (P (proj1 (Z.eqb_neq _ _) T)). exact (left _ _ H q _ (proj1 U)). }
 rewrite (choice _ _ H q _ _ _ _ _ _ Z (width_of _ _ _ I) (left _ _ H q _ (width_of _ _ _ Y)) Old).
 destruct (flag st (id (issue l))) eqn:J;[|reflexivity].
 destruct (allowed _ C J) as [E R].
 unfold bit_at at 1. rewrite (skip _ _ _ _ Y X (width_of _ _ _ I) (width_of _ _ _ F) J).
 change (bit_at st q (bundle l)=false).
 assert (O:bit_at st q (mask0 l)=false).
 { unfold bit_at. rewrite (NpcDeepLdMask.shifted _ _ H _ _ A M).
   apply not_true_iff_false. intro T.
   specialize (G (NpcDeepStaTlbGo.shift_eq _ _ Q T)). congruence. }
 assert (T:atwidth (first l) 64 /\ bit_at st q (first l)=false).
 { destruct (id (prev l)=?0) eqn:Z0.
   - rewrite U. exact (conj (width_of _ _ _ M) O).
   - destruct U as [S0 F0]. split;[exact (width_of _ _ _ F0)|].
     rewrite (combine _ _ H q Q _ _ _ _ _ F0 (left _ _ H q _ S0) (left _ _ H q _ (width_of _ _ _ M))),
        (P (proj1 (Z.eqb_neq _ _) Z0)),O. reflexivity. }
 rewrite (choice _ _ H q _ _ _ _ _ _ F W (left _ _ H q _ (width_of _ _ _ D)) (left _ _ H q _ (proj1 T))).
 destruct (flag st (id (two l))) eqn:A2;[|exact (proj2 T)].
 rewrite (combine _ _ H q Q _ _ _ _ _ D (left _ _ H q _ (proj1 T)) (left _ _ H q _ (width_of _ _ _ N))),
    (proj2 T),orb_false_l.
 unfold bit_at. rewrite (NpcDeepLdMask.shifted _ _ H _ _ B N). apply not_true_iff_false.
 intro HH. specialize (K (NpcDeepStaTlbGo.shift_eq _ _ Q HH)). specialize (R eq_refl). congruence.
Qed.
End Net.
End PipelineStoreDrainChoose.
