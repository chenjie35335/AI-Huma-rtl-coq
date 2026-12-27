From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataSource HumaDutStqDataStage HumaDutStqDataExec0
 HumaDutStqDataExec1 HumaDutStqDataExec2 HumaDutRetire.
Import StqDataSource StqDataStage.
From Huma Require Import HumaDutPipelineExec.
Module StqDataReg.
Lemma nested x a b i w :
  0 <= a -> 0 <= i -> 0 < w -> i+w <= b ->
  cut (cut x a b) i w = cut x (a+i) w.
Proof.
  intros A I W B. unfold cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
  replace (a+b-a) with b by lia. replace (i+w-i) with w by lia.
  replace (a+i+w-(a+i)) with w by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec j w);[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec by lia.
  rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. f_equal. lia.
Qed.
Ltac fields :=
  cbv [contents len previous plain part read_field pick key offset];
  repeat (rewrite cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Z.double Z.succ_double Z.pred_double Pos.pred_double Pos.add Pos.add_carry Pos.succ]).
Lemma issue_value st p :
  cut (contents st (issue p)) 120 32 = word st (id (arg2 p)) mod 2^32.
Proof. unfold issue. fields. apply cut_zero. lia. Qed.
Lemma hold_value st p :
  cut (contents st (hold p)) 120 32 = word st (first p + 25) mod 2^32.
Proof. unfold hold. fields. apply cut_zero. lia. Qed.
Lemma packet_value st p :
  cut (contents st (packet p)) 120 32 = cut (word st (id (picked p))) 120 32.
Proof.
  unfold packet. fields.
  exact (nested (word st (id (picked p))) 58 199 62 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Definition prior st p := word st (id (rs2_id (tag p))).
Definition fresh st p := word st (id (arg2 p)).
Definition next_value st p (b:bool) :=
  if b then if flag_of st (advance p) then fresh st p mod 2^32 else prior st p mod 2^32 else 0.
Lemma d_input d st p b :
  observed d st -> cert p -> rd d st 2 = value 1 (Z.b2z b) ->
  cut (word st (id (next p))) 120 32 = next_value st p b.
Proof.
  intros H (K & A & N & B & C & F & R & S & _) I.
  destruct (PipelineExec.select_packet _ _ (advance p) (picked p) (next p)
    (issue p) (hold p) (packet p) 257 b H A B C F eq_refl eq_refl eq_refl ltac:(lia) R S I)
    as [V D]. rewrite D. destruct b;[|reflexivity].
  rewrite packet_value,V. unfold next_value,prior,fresh. rewrite K.
  destruct (flag_of st (advance p));[apply issue_value|apply hold_value].
Qed.
Lemma latched d st after p :
  observed d st -> DutEdge.updates d st after -> cert p ->
  prior after p = cut (word st (id (next p))) 120 32.
Proof.
  intros H U (_ & _ & N & _ & _ & _ & _ & _ & R).
  exact (PipelineExec.latch _ _ _ (next p) (rs2_id (tag p)) 257 120 32 H U
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) N R).
Qed.
Theorem step start env snapshots j p :
  DutTrace.legal start env snapshots (S j) -> cert p ->
  prior (fst (snapshots (S j))) p =
  next_value (fst (snapshots j)) p (LoadLogic.flag (env j) 2).
Proof.
  intros L C.
  exact (PipelineExec.step start env snapshots j (fun st=>prior st p)
    (fun st=>cut (word st (id (next p))) 120 32) (fun st=>next_value st p) L
    (fun d st a H U=>latched d st a p H U C)
    (fun d st b H=>d_input d st p b H C)).
Qed.
End StqDataReg.

