From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWakeDivPick HumaDutArbKill HumaDutCsrIrq HumaDutPc.
From Huma Require Import HumaDutPipelineWakeDivPins.
Module PipelineWakeDivGo.
Import ExMulCapture PipelineWakeDivPick PipelineWakeDivPins.
Lemma detect d st b :
 observed d st ->
 flag st (id (fire b))=true -> flag st (id (live b))=true /\ word st (id (count b))=0.
Proof.
 intro H. destruct (control b) as (_&_&_&_&_&_&_&_&_&Z&F). destruct (fields b) as (_&_&C&_&_&V&_).
 assert (X:PhysicalGuard.read d st (id (zero_ b)) (word st (id (count b))=?0)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ Z).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   destruct (PhysicalPc.get _ _ H _ _ _ _ C) as [N Y]. unfold rd in Y. rewrite Y.
   change (HumaDutStore.NativeStore.value 1 (Z.land ((Z.b2z (word st (id (count b)) mod 2^4 =? 0) mod 2) mod 2) 1) =
     HumaDutStore.NativeStore.value 1 (Z.b2z (word st (id (count b))=?0))).
   rewrite (Z.mod_small _ _ N). destruct (_=?_);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ F (tap_bit _ _ H _ _ _ V) X)),andb_true_iff,Z.eqb_eq. auto.
Qed.
Lemma allowed d st b :
 observed d st -> flag st (id (next b))=true ->
 flag st 89879=false /\
 (flag st 236994=true -> Z.land (word st (id (nm b))) (word st 165934)=0) /\
 (flag st (id (any_ b))=true \/
   (flag st (id (live b))=true /\ word st (id (count b))<>0)).
Proof.
 intros H X.
 destruct (control b) as (N&C&A&B&G&K&Y&M&T&_).
 destruct (fields b) as (O&_&W&_&_&V&_&_&_&_&_&_&P&_).
 assert (D:proper 32 (direct (nm b) 32)) by (split;[exact (width_of _ _ _ P)|vm_compute;auto]).
 pose proof (ArbKill.conflict _ _ H _ _ _ D G K) as E.
 pose proof (ArbKill.invert _ _ H 175015 288 208 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as Z.
 pose proof (CsrIrq.land _ _ H 7241 295 220 236994 175015 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) Z) as R.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Y R E) as F.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ M F) as L0.
 pose proof (ArbKill.invert _ _ H 53168 288 67 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as J.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ B (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) J) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ T U L0)),!andb_true_iff in X.
 destruct X as [[X Q] S]. apply negb_true_iff in Q. split;[exact Q|]. split.
 - intro P0. rewrite Q,P0 in S. cbn [negb andb] in S. rewrite negb_involutive,Z.eqb_eq in S. exact S.
 - pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ O) (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as A0.
   rewrite (ReadRoute.bit_value _ _ _ _ A0),orb_true_iff in X. destruct X;[now left|right].
   destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ C V (width_of _ _ _ N) H0) as [LV NZ].
   split;[exact LV|]. intro D0.
   assert (Zero:PhysicalGuard.read d st (id (nonzero b)) false).
   { apply (Frame.compute _ _ H _ _ _ _ _ _ N). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
     pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as Y0. unfold rd in Y0. rewrite Y0,D0. reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ Zero) in NZ. discriminate.
Qed.
End PipelineWakeDivGo.
