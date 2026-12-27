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
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqEdge.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutArbBus HumaDutStqWrite.
Import ArbBus.
From Huma Require Import HumaDutPclenFifoData.
Import PclenFifoData.
From Huma Require Import HumaDutPclenFifoRead HumaDutPclenFifoMask.
Import PclenFifoRead PclenFifoMask.
From Huma Require Import HumaDutStq HumaDutNpc HumaDutPclenRead HumaDutPclenFifoBus HumaDutPclenFront HumaDutPclenHold HumaDutMatchFtqRead HumaDutMatchReplay.
Import PclenFifoBus MatchReplay.

From Huma Require Import HumaDutPclenFifoEdge HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BEdge
 HumaDutMatchF2BRead HumaDutMatchF2BMask HumaDutMatchHold HumaDutMatchSource HumaDutNpcDeepJalWriteBus
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWritePc.

From Huma Require Import HumaDutNpcDeepJalFifoBits.
Module NpcDeepJalFifoEdge.
Import NpcDeepJalFifoBits MatchFront.
Local Opaque data regs.
Lemma high x a w i : 0<=a -> 0<w<=i -> Z.testbit (StqWrite.cut x a w) i=false.
Proof.
 intros A W. unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
 rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma old d st q i : observed d st -> 0<=q<8 -> 0<=i<1151 ->
 Z.testbit (val st regs) (i+ofs q) = Z.testbit (entry st q) i.
Proof.
 intros H Q I.
 pose proof (ArbBus.slice d st regs (ofs q) 1151 (Some (src q)) H reg_valid
    ltac:(unfold ofs;lia) ltac:(lia) ltac:(rewrite size_regs;unfold ofs;lia) (proj1 (field_regs _ Q))) as A.
 change (StqWrite.cut (val st regs) (ofs q) 1151 = entry st q) in A.
 rewrite <- A,cut by (unfold ofs;lia). reflexivity.
Qed.
Lemma step init env s j q a w t :
 DutTrace.legal init env s (S j) -> 0<=q<8 -> 0<=a -> 0<w -> a+w<=1151 -> layout a w t ->
 let st:=cycle s j in let after:=cycle s (S j) in
 StqWrite.cut (entry after q) a w=
 if put st q then ArbBus.read st w t else StqWrite.cut (entry st q) a w.
Proof.
 intros L Q A W B T st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (ff q Q)) as E.
 change (entry after q=StqWrite.cut (word st 276704) (ofs q) 1151) in E.
 rewrite E,(bus d st H).
 pose proof (ArbBus.slice d st data (a+ofs q) w t H data_valid ltac:(unfold ofs;lia) W
   ltac:(rewrite size_data;unfold ofs;lia) (T q Q)) as G. rewrite <-G.
 apply Z.bits_inj. intros i. destruct (Z_lt_ge_dec i 0);[now rewrite !Z.testbit_neg_r by lia|].
 destruct (Z_lt_ge_dec i w).
 2:{ destruct (put st q);rewrite !high by (unfold ofs;lia);reflexivity. }
 rewrite cut,cut by (unfold ofs;lia).
 destruct (shape d st H) as [D M].
 assert (R:0<=i+a+ofs q<9208) by (unfold ofs;lia).
 unfold updated,put. destruct (en st);cbn [andb];[|rewrite cut by lia;exact (old d st q (i+a) H Q ltac:(lia))].
 unfold changed. rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia.
 rewrite M,(PclenFifoEdge.mask_bit _ _ (i+a) D Q ltac:(lia)),(old d st q (i+a) H Q ltac:(lia)).
 destruct (q=?tail st);rewrite cut by (unfold ofs;lia);cbn [orb andb];rewrite ?orb_false_r,?Z.add_assoc;reflexivity.
Qed.
Theorem sent init env s j q u a w t :
 DutTrace.legal init env s j -> 0<=q<8 -> 0<=a -> 0<w -> a+w<=1151 -> layout a w t ->
 stored s j q=Sent u ->
 StqWrite.cut (entry (cycle s j) q) a w=ArbBus.read (cycle s u) w t.
Proof.
 induction j as [|j IH];intros L Q A W B T E;[discriminate|].
 rewrite (step _ _ _ _ _ _ _ _ L Q A W B T).
 cbn [stored] in E. change (MatchF2BEdge.writes (cycle s j) q) with (put (cycle s j) q) in E.
 destruct (put (cycle s j) q);[inversion E;reflexivity|exact (IH (DutEdge.previous _ _ _ _ L) Q A W B T E)].
Qed.
End NpcDeepJalFifoEdge.
