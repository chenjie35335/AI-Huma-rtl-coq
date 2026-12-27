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
From Huma Require Import HumaDutPclenRead.
Import PclenRead.
Module PipelineFenceRvc.
Definition port := Port (L 130163 218 367) (L 130171 222 272) (L 130136 222 271) (L 130145 247 160) (L 130154 250 238) 362760 456.
Lemma cert : wired O 6 8 (StqPack.expr array) port /\
  drives (L 130157 251 86) 1 (extract (op (result port)) (tap_expr 3 (FetchLine.off O))).
Proof. vm_compute; repeat constructor; discriminate. Qed.
Theorem same d st : observed d st -> routed d st -> word st 130157=word st (Npc.rvc O).
Proof.
 intros H U. rewrite (proj2 (proj2 (PclenRead.read _ _ O H U ltac:(lia)))).
 destruct cert as [W D]. destruct (PclenRead.cert O ltac:(lia)) as (T & J & _).
  pose proof (address d st H _ 6 (or_intror eq_refl) T) as A.
  pose proof (good_tap d st H 3 _ ltac:(lia) J) as B.
  change (0<=ftq st O<64) in A.
  assert (Bound:0<=item st (ftq st O)<2^8) by (apply Z.mod_pos_bound;lia).
  pose proof (access d st H O 6 8 (StqPack.expr array) port (item st (ftq st O))
    (or_intror eq_refl) ltac:(lia) T W U Bound
    (fun Q => array_shift d st H _ _ A Q)) as E.
  pose proof (compute _ _ H _ _ _ _ _ _ D (shift_bit _ _ _ _ _ _ E B)) as R.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
  rewrite selected in R by exact A. cbn [id last] in R. unfold word at 1. rewrite R. reflexivity.
Qed.
End PipelineFenceRvc.
