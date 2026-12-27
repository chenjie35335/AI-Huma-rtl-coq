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

From Huma Require Import HumaDutNpcDeepJalWriteBus HumaDutNpcDeepJalWriteLatch HumaDutNpcDeepJalWritePc
 HumaDutNpcDeepJalWritePcMask HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin HumaDutWbRobRetained.

Module NpcDeepJalWriteHistory.
Import FtqPcBank NpcDeepArray NpcDeepJalWritePc NpcDeepJalRead.
Local Opaque vector contents mem.
Lemma pc seed env s j q l : DutTrace.legal seed env s (S j) ->
  0<=q<64 -> 0<=l<8 -> writes (fst(s j)) q=true ->
  pc_at (fst(s(S j))) q l=input_pc (fst(s j)) l mod 2^32.
Proof.
 intros L Q B R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (Frame.at_edge _ _ _ _ L) as [a A].
 pose proof (proj1 (NpcDeepStable.packed _ _ _ _ A Q B)) as Y.
 change (0<=pc_at (fst(s(S j))) q l<2^32) in Y.
 apply Z.bits_inj. intro i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
 destruct (Z_lt_ge_dec i 32).
 - rewrite Z.mod_pow2_bits_low by lia. unfold pc_at.
   rewrite (NpcDeepArray.latch _ _ _ _ (Z.to_nat (q*8+l)) L ltac:(lia)).
   rewrite MatchFtqEdge.cut by (unfold offset;lia).
   replace (i+offset (Z.to_nat (q*8+l))) with (position q l i)
    by (unfold offset,position,NpcDeepMask.start;lia).
   pose proof (base _ _ H) as V.
   exact (eq_trans (walk _ _ H _ _ _ _ q l i 0 NpcDeepStages.checked V V Q B ltac:(lia)
     NpcDeepJalWritePcMask.checked ltac:(lia) eq_refl R) (complete _ _ _ _ B)).
 - rewrite <- (Z.mod_small _ _ Y). now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Definition taken st l:=PclenRead.lane_bit (NpcDeepJalWriteBus.payload st) l=?1.
Theorem latest seed env s j q l h :
 DutTrace.legal seed env s j -> 0<=q<64 -> 0<=l<8 -> MatchFtqOrigin.last_write s j q h ->
 let st:=fst(s j) in let old:=fst(s h) in
 dir st q l=taken old l /\ target st q=word old 173600 /\ pc_at st q l=input_pc old l mod 2^32.
Proof.
 induction j as [|j IH];intros L Q B [T [W F]] st old;[lia|].
 pose proof (NpcDeepJalWriteEdge.direction _ _ _ _ _ L Q) as D.
 pose proof (NpcDeepJalWriteEdge.target _ _ _ _ _ L Q) as G.
 unfold dir,target,st.
 change ((PclenRead.lane_bit (NpcDeepJalWriteDirection.row (fst(s(S j))) q) l=?1)=taken old l /\
    NpcDeepJalWriteTarget.row (fst(s(S j))) q=word old 173600 /\
    pc_at (fst(s(S j))) q l=input_pc old l mod 2^32).
 rewrite D,G. destruct (Nat.eq_dec h j) as [E|E].
 - subst h. change (writes (fst(s j)) q=true) in W. rewrite W. split;[reflexivity|].
   split;[reflexivity|exact (pc _ _ _ _ _ _ L Q B W)].
 - pose proof (F j ltac:(lia)) as R. change (writes (fst(s j)) q=false) in R. rewrite R.
   change (pc_at (fst(s(S j))) q l) with (NpcDeepStable.entry (fst(s(S j))) q l).
   rewrite (NpcDeepStable.preserve _ _ _ _ _ _ L Q B R).
   exact (IH (DutEdge.previous _ _ _ _ L) Q B ltac:(split;[lia|split;[exact W|intros m M;apply F;lia]])).
Qed.
End NpcDeepJalWriteHistory.
