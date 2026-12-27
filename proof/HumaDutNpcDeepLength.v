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
From Huma Require Import HumaDutFtqPcBank HumaDutFtqPcIndex HumaDutFtqPcRead HumaDutRobDoneIssueData.
Import FtqPcBank FtqPcIndex FtqPcRead.
From Huma Require Import HumaDutNpcDeepIndex HumaDutNpcDeepRelay HumaDutDest HumaDutCapture HumaDutCapture0
  HumaDutStqPack HumaDutPclenBank HumaDutPclenRead HumaDutMatchFtqRead HumaDutMatchPort.
From Huma Require Import HumaDutNpcDeepPorts HumaDutStq HumaDutLoadCore.
Import LoadLogic.
Module NpcDeepLength.
Import NpcDeepIndex NpcDeepPorts PclenBank.
Theorem issue_bit d st l : observed d st -> routed d st ->
  let q:=addr (issue l) st 6 in let a:=addr (issue l) st 3 in
  0<=q<64 /\ 0<=a<8 /\
  NpcDeepRelay.short st l = (PclenRead.lane_bit (PclenRead.row st q) a =? 1).
Proof.
  intros H U q a. destruct (wired_bit l) as [W D].
  pose proof (address _ _ _ H (ready l) 6 (or_intror eq_refl)) as A.
  pose proof (good_tap d st H 3 _ ltac:(lia) (ready l 3 (or_introl eq_refl))) as B.
  change (0<=q<64) in A.
  split;[exact A|]. split;[exact (proj1 B)|].
  assert (Bound:0<=item st q<2^8) by (apply Z.mod_pos_bound;lia).
  pose proof (access (issue l) d st H (ready l) 6 8 (StqPack.expr array) (lengths l) (item st q)
    (or_intror eq_refl) ltac:(lia) W U Bound
    (fun Q => array_shift d st H _ _ A Q)) as E.
  pose proof (compute _ _ H _ _ _ _ _ _ D (PclenRead.shift_bit _ _ _ _ _ _ E B)) as R.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in R.
  rewrite selected in R by exact A.
  assert (X:NpcDeepRelay.short st l = flag st (id (bit_out l))) by (destruct l; reflexivity). rewrite X.
  change (flag st (id (bit_out l)) = (PclenRead.lane_bit (PclenRead.row st q) a =? 1)).
  unfold flag,word at 1. rewrite R. reflexivity.
Qed.
End NpcDeepLength.
