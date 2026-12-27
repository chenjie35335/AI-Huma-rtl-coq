From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutExMulCapture HumaDutArbKill HumaDutCsrIrq HumaDutExDiv.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBHeldStage HumaDutStqFastTypeQBHeldUnit1
 HumaDutStqFastTypeQBHeldUnit3.
From Huma Require Import HumaDutPipelineWakeInput HumaDutStqFastTypeQBHeldMaskGate
 HumaDutNpcDeepLdIqDivMask HumaDutNpcDeepLdIqDeny.
Module PipelineWakeSocket.
Import PipelineWakeInput ExAluEnable StqFastTypeQBHeldStage ExMulCapture StqFastTypeQBHeldFeedback.
Lemma valid_next st after p : PrfEdge.timing st after -> setup p ->
 flag st (id (held p))=true -> flag after (id (valid p))=true.
Proof.
 intros T (_&_&W&_&_&M&_&B&C&D&F&_) Y.
 rewrite (captured _ _ _ _ T F).
 destruct T as (d&a&H&_&R&_).
 rewrite (validity _ _ H _ _ M (width_of _ _ _ C) D R).
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C
  (tap_bit _ _ H _ _ _ W) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))),Y. reflexivity.
Qed.
Lemma enabled d st p x m :
 observed d st -> setup p -> StqFastTypeQBHeldMaskGate.gate p x m ->
 flag st (id (valid p))=true -> flag st 89879=false ->
 (flag st 236994=true -> Z.land (word st (id x)) (word st 165934)=0) ->
 flag st (id (en p))=true.
Proof.
 intros H (_&_&_&V&_&_&_&_&_&_&_&K&Y&G&A) (T&W&M) E F L0.
 pose proof (ArbKill.conflict _ _ H _ _ _ T W M) as R.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ K
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) R) as O.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ G O) as N.
 pose proof (ArbKill.invert _ _ H 53168 288 67 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as J.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Y (tap_bit _ _ H _ _ _ V) J) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ A U N)),E,F.
 change (pick st 32 (direct x 32)) with (word st (id x)).
 destruct (flag st 236994);[rewrite (L0 eq_refl)|];reflexivity.
Qed.
Lemma nominal d st b :
 observed d st -> flag st (id (valid (socket b)))=true -> flag st 89879=false ->
 (flag st 236994=true -> Z.land (NpcDeepLdIqDivMask.initial_mask st b) (word st 165934)=0) ->
 flag st (id (ExDiv.en (NpcDeepLdIqDeny.lane b)))=true.
Proof.
 intros H E F L0. destruct b.
 - exact (enabled _ _ _ (L 236820 849 848) (L 52855 59 119) H (proj1 StqFastTypeQBHeldUnit3.wired)
      ltac:(vm_compute;repeat constructor;discriminate) E F L0).
 - exact (enabled _ _ _ (L 236704 849 732) (L 52783 59 115) H (proj1 StqFastTypeQBHeldUnit1.wired)
      ltac:(vm_compute;repeat constructor;discriminate) E F L0).
Qed.
End PipelineWakeSocket.
