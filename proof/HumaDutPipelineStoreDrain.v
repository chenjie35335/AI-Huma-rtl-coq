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
From Huma Require Import HumaDutPipelineStoreDrainChoose HumaDutPipelineStoreDrainReady
 HumaDutStq HumaDutSqNextWb HumaDutReclaim HumaDutStqWrite.
Module PipelineStoreDrain.
Import ReadZero PipelineStoreDrainPins PipelineStoreDrainChoose NpcDeepLdIqRpBits.
Section Trace.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis V:routed d st.
Variable q:Z.
Hypothesis Q:0<=q<64.
Hypothesis C:SqNextWb.committed st q=false.
Lemma empty_sink i:(i<4)%nat -> bit_at st q (sink (at_lane i))=false.
Proof.
 induction i as [|i IH];intro I;
 pose proof (cert _ I) as [G D];apply (PipelineStoreDrainChoose.select _ _ H V q Q _ G D).
 - exact (PipelineStoreDrainReady.zero _ _ 0%nat _ H ltac:(lia) Q C).
 - exact (PipelineStoreDrainReady.zero _ _ 1%nat _ H ltac:(lia) Q C).
 - intro X. contradiction X. reflexivity.
 - pose proof (PipelineStoreDrainReady.zero _ _ (2*S i)%nat _ H ltac:(lia) Q C) as Z.
   do 3 (destruct i;[exact Z|]);lia.
 - pose proof (PipelineStoreDrainReady.zero _ _ (2*S i+1)%nat _ H ltac:(lia) Q C) as Z.
   do 3 (destruct i;[exact Z|]);lia.
 - intro. specialize (IH ltac:(lia)). do 3 (destruct i;[exact IH|]);lia.
Qed.
Theorem clear: StqWrite.grab st (Stq.Pin 333181 531 605) q 1=0.
Proof.
 pose proof (empty_sink 3%nat ltac:(lia)) as W.
 change (Z.testbit (word st 333181) q=false) in W.
 rewrite <-Reclaim.extract,Z.eqb_neq in W by lia.
 pose proof (bitSlice_bounds q (q+1) (word st 333181)) as B.
 replace (Z.max 0 (q+1-q)) with 1 in B by lia.
 change (bitSlice (word st 333181) q (q+1)=0). lia.
Qed.
End Trace.
End PipelineStoreDrain.
