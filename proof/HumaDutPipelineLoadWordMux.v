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

From Huma Require Import HumaDutPipelineLoadWordBank HumaDutNpcBankCheck HumaDutReadZero
 HumaDutLoadCore HumaDutNpcDeepLdWires HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineWriteDc HumaDutExLoadResponse
 HumaDutPc.
Module PipelineLoadWordMux.
Import Bus ReadZero LoadLogic NpcBankCheck PipelineLoadWordPins.
Definition device st q:=flag st (id (NpcDeepLdEligible.mm (NpcDeepLdEligible.route q))).
Definition cached st q:=PipelineWriteDc.returned st q && flag st (id (NpcDeepLdWires.wires q 49%nat)).
Lemma select d st q:observed d st -> 0<=q<64 ->
 let r:=row q in PipelineLoadWordBank.read st q=
 if device st q then word st (id (x r)) else
 if cached st q then word st (id (y r)) else word st (id (rest r)).
Proof.
 intros H Q r. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold test in V. rewrite Z2Nat.id in V by lia. cbv zeta in V. fold r in V.
 destruct (andb_prop _ _ V) as [V1 E3]. destruct (andb_prop _ _ V1) as [V2 E2].
 destruct (andb_prop _ _ V2) as [V3 E1]. destruct (andb_prop _ _ V3) as [V4 C].
 destruct (andb_prop _ _ V4) as [V5 B]. destruct (andb_prop _ _ V5) as [V6 A].
 destruct (andb_prop _ _ V6) as [V7 T]. destruct (andb_prop _ _ V7) as [V8 U].
 destruct (andb_prop _ _ V8) as [V9 R]. destruct (andb_prop _ _ V9) as [V10 Y].
 destruct (andb_prop _ _ V10) as [M X].
 apply Z.eqb_eq in E1,E2,E3. apply drive_ok in A,B,C.
 pose proof (logical _ _ H _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_ok _ _ _ U))
   (tap_bit _ _ H _ _ _ (width_ok _ _ _ T))) as G.
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) B G
   (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ Y)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ R))) as W.
 rewrite (PipelineLoadWordPins.value _ _ Q). fold r.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) A
   (tap_bit _ _ H _ _ _ (width_ok _ _ _ M))
   (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ X)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))).
 unfold device,cached,PipelineWriteDc.returned.
 rewrite W,E1,E2,E3,(proj2 (PipelineWriteDc.linked_q _ Q)). reflexivity.
Qed.
End PipelineLoadWordMux.
