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
Import MatchFtqMask.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutFtqPcBank.
From Huma Require Import HumaDutPclenBus HumaDutNpcDeepMask.
From Huma Require Import HumaDutNpcDeepArray HumaDutNpcDeepBus HumaDutNpcDeepStages HumaDutNpcNextHistory HumaDutPclenEdge.
Module NpcDeepStable.
Import FtqPcBank NpcDeepMask NpcDeepArray.
Definition entry st q l := nth (Z.to_nat (q*8+l)) (contents st) 0.
Local Opaque vector contents mem.
Lemma value_unique w a b : value w a = value w b -> a=b. Proof. intro E;now injection E. Qed.
Lemma packed d st q l : observed d st -> 0<=q<64 -> 0<=l<8 ->
  0<=entry st q l<2^32 /\
  (forall i, 0<=i<32 -> Z.testbit (pack st mem) (i+offset (Z.to_nat (q*8+l))) = Z.testbit (entry st q l) i).
Proof.
  intros H Q L.
  destruct (packed_vector d st H) as [_ [B [z [V T]]]].
  assert (E:pack st mem=z) by (apply (value_unique 16384);exact (eq_trans (eq_sym (proj2 (base _ _ H))) V)). subst z.
  assert (N:nth_error (contents st) (Z.to_nat (q*8+l))=Some (entry st q l)) by (apply nth_error_nth';lia).
  destruct (T _ _ N) as [X A]. split;[exact X|].
  intros i I. unfold offset. rewrite <- (A i I). f_equal. lia.
Qed.
Lemma preserve seed env snapshots j q l : DutTrace.legal seed env snapshots (S j) ->
  0<=q<64 -> 0<=l<8 -> MatchFtqEdge.writes (fst (snapshots j)) q=false ->
  entry (fst (snapshots (S j))) q l = entry (fst (snapshots j)) q l.
Proof.
  intros L Q B R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (Frame.at_edge _ _ _ _ L) as [a A].
  destruct (packed _ _ _ _ H Q B) as [X E]. pose proof (proj1 (packed _ _ _ _ A Q B)) as Y.
  apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec i 32).
  - rewrite <- E by lia. unfold entry. rewrite (NpcDeepArray.latch _ _ _ _ (Z.to_nat (q*8+l)) L ltac:(lia)).
    rewrite MatchFtqEdge.cut by (unfold offset;lia).
    replace (i+offset (Z.to_nat (q*8+l))) with ((i+(7-l)*32)+start q) by (unfold offset,start;lia).
    pose proof (base _ _ H) as V.
    exact (NpcDeepBus.walk _ _ H _ _ _ _ q (i+(7-l)*32) NpcDeepStages.checked V V Q ltac:(lia) R (fun _ => eq_refl)).
  - rewrite <- (Z.mod_small _ _ Y), <- (Z.mod_small _ _ X). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Definition retained (snapshots:nat->IFF) k j q :=
  forall t, (k<=t<j)%nat -> MatchFtqEdge.writes (fst (snapshots t)) q=false.
Theorem unchanged seed env snapshots j k q l : DutTrace.legal seed env snapshots j ->
  (k<=j)%nat -> 0<=q<64 -> 0<=l<8 -> retained snapshots k j q ->
  entry (fst (snapshots j)) q l = entry (fst (snapshots k)) q l /\
  PclenRead.row (fst (snapshots j)) q = PclenRead.row (fst (snapshots k)) q.
Proof.
  induction j as [|j IH];intros L K Q B R.
  - replace k with 0%nat by lia. now split.
  - destruct (Nat.eq_dec k (S j)) as [->|N];[now split|].
    rewrite (preserve _ _ _ _ _ _ L Q B (R j ltac:(lia))), (PclenEdge.edge _ _ _ _ _ L Q), (R j ltac:(lia)).
    apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia|exact Q|exact B|].
    intros t T. apply R. lia.
Qed.
End NpcDeepStable.
