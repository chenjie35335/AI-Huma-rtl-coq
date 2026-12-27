From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineWriteIndex HumaDutPipelineWriteDcl HumaDutPipelineWriteL3
 HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteRsPins.
Import PipelineWriteRsPins.

From Huma Require Import HumaDutPipelineWriteRsMux HumaDutPipelineLoadSelect HumaDutPipelineWriteReplyPins
 HumaDutNpcDeepLdWires HumaDutPipelineWriteFault.
Module PipelineEpochGate.
Local Opaque pin.
Lemma open_ d st q i:observed d st -> 0<=q<64 -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned st q i -> flag st (id (gate q i))=true.
Proof.
 intros H Q I (T&W0&_&V&_).
 destruct (verified _ Q) as [_ [_ R]]. destruct (R i I) as (_&_&D&Y).
 destruct (ports _ I) as (_&_&J&B&A&C).
 assert (X:PhysicalGuard.read d st (id (snd (pair i))) (negb (pick st 1 (PipelineWriteDcl.top i)=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   pose proof (RobFlags.bit_at _ _ H _ J) as Z. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *.
   rewrite Z. destruct (pick st 1 (PipelineWriteDcl.top i)=?1);reflexivity. }

 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)))),
   (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ B)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ C)))),T,(ReadRoute.bit_value _ _ _ _ X),W0,
   (ReadRoute.bit_value _ _ _ _ (PipelineWriteRsMux.compare_id _ _ _ H Q _ I)).
 change (pick st 6 (index i)=q) in V. rewrite V,Z.eqb_refl. reflexivity.
Qed.
Lemma replay d st q i l:observed d st -> 0<=q<64 -> (14<=l<=i /\ i<18)%nat ->
 PipelineLoadSelect.selected st q l ->
 word st (id (PipelineWriteReplyPins.ok q i))=1 ->
 word st (id (snd (PipelineWriteDcl.access l)))=0.
Proof.
 intros H Q. induction i as [|i IH];[lia|]. intros T Sel V.
 pose proof (proj2 (PipelineWriteReplyPins.verified _ Q)) as D.
 assert (I:(14<=S i<18)%nat) by lia.
 pose proof (PipelineWriteReplyPins.pin _ I) as O.
 rewrite (PipelineWriteRsMux.sample _ _ _ H Q (S i) PipelineWriteReplyPins.ok 1 (op (PipelineWriteReplyPins.replay (S i))) _ I ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ O))
   ltac:(intros m M;exact (width_of _ _ _ (D m M))) (D _ I)) in V.
 destruct (Nat.eq_dec l (S i)) as [->|M].
 - rewrite (proj1 (proj2 Sel)) in V.
   destruct (PipelineWriteDcl.verify _ I) as (_&_&A&_).
   exact (PipelineWriteDcl.replay _ _ _ _ H A O (proj2 (Z.eqb_eq _ _) V)).
 - rewrite (proj2 (proj2 Sel) (S i) ltac:(lia)),(proj2 (Nat.eqb_neq (S i) 14) ltac:(lia)) in V.
   replace (S i-1)%nat with i in V by lia. exact (IH ltac:(lia) Sel V).
Qed.
End PipelineEpochGate.
