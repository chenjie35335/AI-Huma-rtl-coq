From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.

From Huma Require Import HumaDutNpcDeepMask HumaDutNpcDeepBus HumaDutNpcDeepStages HumaDutNpcDeepArray
 HumaDutNpcDeepStable HumaDutFtqPcBank HumaDutNpcDeepJalWriteEdge.

Module NpcDeepJalWritePcMask.
Import NpcDeepMask NpcDeepBus.
Definition block a:=Z.shiftl (Z.ones 32) ((7-a)*32).
Definition correct p a:=drives (src p) 256
  (VExprCond (node 177186) (RV.lit 256 (block a)) (RV.lit 256 0)).
Fixpoint masks ps a := match ps with
 | [] => True
 | p::ps => correct p a /\ masks ps (a+1)
 end.
Lemma checked : masks NpcDeepStages.stages 0.
Proof. cbn [masks NpcDeepStages.stages]. repeat apply conj;[vm_compute;reflexivity .. |exact I]. Qed.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Lemma high : rd d st 177186=value 1 1.
Proof.
  destruct PclenMask.cert as (T&I&A&B&C&D&F).
  destruct (good_tap d st H 6 (Tap 255825 6 None 862 1093) ltac:(lia) (conj T eq_refl)) as [X R].
  change (0<=tail st<64) in X. change (rd d st 255825 = value 6 (tail st)) in R.
  pose proof (compute _ _ H _ _ _ _ _ _ I (MatchFtqMask.inv d st _ X R)) as K.
  destruct (FtqPcIndex.valid d st 177183 6 (tail st) (or_intror eq_refl) X K) as [L [_ G]].
  pose proof (compute _ _ H _ _ _ _ _ _ A G) as U.
  pose proof (compute _ _ H _ _ _ _ _ _ B (negative d st _ X K)) as V.
  assert (J:ev d st (RV.resize 1 gate) = value 1 1).
  { unfold ev,gate,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V. reflexivity. }
  pose proof (compute _ _ H _ _ _ _ _ _ C J) as Y.
  exact Y.
Qed.
Lemma selected p a : 0<=a<8 -> correct p a -> word st (id (src p))=block a.
Proof.
 intros I T. unfold correct in T. apply (same d st _ 256). apply (wiring _ _ H _ _ _ _ _ _ T ltac:(lia)).
 pose proof high as E. unfold Select.good,ev,node. cbn [evalExpr]. unfold rd in E. rewrite E.
 assert (U:a=Z.of_nat (Z.to_nat a)) by lia. rewrite U. remember (Z.to_nat a) as n.
 do 8 (destruct n;[vm_compute;repeat split;discriminate|]);lia.
Qed.
Lemma at_lane p a q l i : correct p a -> 0<=a<8 -> 0<=q<64 -> 0<=l<8 -> 0<=i<32 -> q=tail st ->
 Z.testbit (moved st (src p)) (i+(7-l)*32+start q)=(l=?a).
Proof.
 intros T A Q B I R. unfold moved. rewrite <-R,(selected p a A T),Z.shiftl_spec by (unfold start;lia).
 rewrite Z.add_simpl_r. unfold block.
 destruct (l=?a) eqn:E.
 - apply Z.eqb_eq in E. rewrite Z.shiftl_spec,Z.ones_spec_low by lia. reflexivity.
 - apply Z.eqb_neq in E. destruct (Z_lt_ge_dec l a).
   + rewrite Z.shiftl_spec,Z.ones_spec_high by lia. reflexivity.
   + rewrite Z.shiftl_spec_low by lia. reflexivity.
Qed.
End Check.
End NpcDeepJalWritePcMask.
