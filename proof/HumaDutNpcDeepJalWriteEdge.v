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
From Huma Require Import HumaDutNpcDeepJalWriteBus HumaDutNpcDeepJalWriteLatch HumaDutNpcDeepJalWriteMask.
Module NpcDeepJalWriteEdge.
Import NpcDeepJalWriteBus.
Section Bits.
Variable w:Z.
Hypothesis W:0<w.
Lemma width_multiple n : exists k, width w n = k*w.
Proof.
  induction n;cbn [width]. exists 1. lia.
  destruct IHn as [k E]. exists (k+k). nia.
Qed.
Lemma copy_bit n x j i : 0<=i<w -> 0<=i+j*w<width w n ->
  Z.testbit (copies w x n) (i+j*w) = Z.testbit x i.
Proof.
  revert j. induction n;cbn [width copies];intros j I B.
  - replace (i+j*w) with i by (destruct (Z.lt_trichotomy j 0) as [I0|[I0|I0]];nia). reflexivity.
  - unfold LoadLogic.parts. rewrite Z.lor_spec.
    destruct (Z_lt_ge_dec (i+j*w) (width w n)).
    + rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by nia. exact (IHn j I ltac:(nia)).
    + rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high _ _ (i+j*w)),orb_false_r,Z.mod_pow2_bits_low by nia.
      destruct (width_multiple n) as [k E].
      replace (i+j*w-width w n) with (i+(j-k)*w) by nia. apply IHn;nia.
Qed.
Lemma mask_bit t q i : 0<=t<64 -> 0<=q<64 -> 0<=i<w ->
  Z.testbit (Z.shiftl (Z.ones w) ((63-t)*w)) (i+(63-q)*w) = (q =? t).
Proof.
  intros T Q I. destruct (q =? t) eqn:B.
  - apply Z.eqb_eq in B. rewrite Z.shiftl_spec,Z.ones_spec_low by nia. reflexivity.
  - apply Z.eqb_neq in B. destruct (Z_lt_ge_dec q t).
    + rewrite Z.shiftl_spec,Z.ones_spec_high by nia. reflexivity.
    + rewrite Z.shiftl_spec_low by nia. reflexivity.
Qed.


Lemma update st q t x m key :
 0<=q<64 -> ok t -> size t=64*w -> at_offset t ((63-q)*w)=Some (key,w) ->
 0<=tail st<64 -> word st m=Z.shiftl (Z.ones w) ((63-tail st)*w) ->
 0<=x<2^w ->
 bitSlice (data w st x m t) ((63-q)*w) ((63-q)*w+w) =
 if writes st q then x else word st key mod 2^w.
Proof.
 intros Q O S0 K T M X.
 rewrite bitSlice_alt by nia. unfold bitSlice'. replace ((63-q)*w+w-(63-q)*w) with w by nia.
 rewrite <-Z.shiftr_div_pow2 by nia. apply Z.bits_inj. intro i.
 destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
 destruct (Z_lt_ge_dec i w).
 - rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by nia.
   assert (R:0<=i+(63-q)*w<64*w) by nia.
   pose proof (proj2 (proj2 (leaf_bits st _ _ _ _ O K)) i ltac:(lia)) as A.
   assert (E:Z.testbit (pack st t) (i+(63-q)*w)=Z.testbit (word st key mod 2^w) i)
     by (rewrite Z.mod_pow2_bits_low by lia;exact A).
   unfold data,writes. destruct (enabled st);[|exact E].
   unfold updated. rewrite Z.lor_spec,!Z.land_spec,invert_bit by lia.
   rewrite M,(mask_bit _ _ i T Q ltac:(lia)),E.
   rewrite (copy_bit 6 _ (63-q) i ltac:(lia) ltac:(cbn [width];lia)).
   destruct (q=?tail st);cbn [andb orb negb];now rewrite ?orb_false_r.
 - assert (B:0<=(if writes st q then x else word st key mod 2^w)<2^w).
   { destruct (writes st q);[exact X|apply Z.mod_pos_bound;lia]. }
   rewrite <- (Z.mod_small _ _ B). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End Bits.
Theorem direction seed env s j q :
 DutTrace.legal seed env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in let after:=fst(s(S j)) in
 NpcDeepJalWriteDirection.row after q =
 if writes st q then payload st else NpcDeepJalWriteDirection.row st q.
Proof.
 intros L Q st after. unfold after,st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 rewrite (NpcDeepJalWriteDirection.latch _ _ _ _ _ L Q), (NpcDeepJalWriteBus.direction _ _ H).
 destruct (PclenMask.shape _ _ H) as [T M].
 exact (update 8 ltac:(lia) st q _ _ _ _ Q NpcDeepJalDirection.registers eq_refl
    (NpcDeepJalDirection.field _ Q) T M (proj1 (bits _ _ H))).
Qed.
Theorem target seed env s j q :
 DutTrace.legal seed env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in let after:=fst(s(S j)) in
 NpcDeepJalWriteTarget.row after q =
 if writes st q then word st 173600 else NpcDeepJalWriteTarget.row st q.
Proof.
 intros L Q st after. unfold after,st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 rewrite (NpcDeepJalWriteTarget.latch _ _ _ _ _ L Q), (NpcDeepJalWriteBus.target _ _ H).
 destruct (NpcDeepJalWriteMask.shape _ _ H) as [T M].
 exact (update 32 ltac:(lia) st q _ _ _ _ Q NpcDeepJalTarget.registers eq_refl
    (NpcDeepJalTarget.field _ Q) T M (proj1 (PhysicalPc.get d st H 173600 32 361 16 ltac:(vm_compute;auto)))).
Qed.
End NpcDeepJalWriteEdge.
