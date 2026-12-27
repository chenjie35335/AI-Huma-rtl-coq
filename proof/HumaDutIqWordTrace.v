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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.

From Huma Require Import HumaDutWalkNextIqArray HumaDutMatchDiagField.
Import MatchDiagField WalkIq.
From Huma Require Import HumaDutWalkNextIqField HumaDutWalkNextIqBus HumaDutWalkNextIqMask
  HumaDutWalkNextBareGroup HumaDutMatchDiagTrace.
Import MatchDiagTrace WalkIqField WalkIqBus WalkIqMask.
From Huma Require Import HumaDutIqWord HumaDutWalkNextIqStep HumaDutWalkNextIqRead
 HumaDutWalkNextIqOrigin HumaDutMatchSource HumaDutMatchFront HumaDutStq.
Module IqWordTrace.
Import MatchSource MatchFront.
Lemma step init env s j q l : DutTrace.legal init env s (S j) -> 0<=q<16 -> 0<=l<8 ->
 instruction (WalkIq.item (cycle s (S j)) q) l=instruction (WalkIqStep.group (cycle s j) q) l.
Proof.
 intros L Q B. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 unfold instruction,cycle. rewrite (IqWord.read _ _ _ Q B),(IqWord.edge _ _ _ _ q l L Q B).
 unfold IqWord.next_word,IqWord.update. cbn [pick key offset]. rewrite (WalkIqBus.bus _ _ H).
 unfold IqWord.address. apply Z.bits_inj. intro i.
 rewrite !slice_bits by (unfold WalkIq.start;lia).
 destruct ((i <? 0) || (32 <=? i)) eqn:E;[reflexivity|].
 rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E.
 replace (i+(WalkIq.start q+130+l*32)) with (i+(130+32*l)+WalkIq.start q) by lia.
 exact (WalkIqStep.written d _ q (i+(130+32*l)) H Q ltac:(lia)).
Qed.
Lemma stored init env s k q t l : DutTrace.legal init env s k ->
 0<=q<16 -> 0<=l<8 -> WalkIqOrigin.producer s k q=Some t ->
 instruction (WalkIq.item (cycle s k) q) l=instruction (WalkGroup.source (cycle s t)) l.
Proof.
 induction k as [|k IH];intros L Q B R;[discriminate|]. rewrite (step _ _ _ _ _ _ L Q B).
 cbn [WalkIqOrigin.producer] in R. unfold WalkIqStep.group.
 change (WalkIqOrigin.cycle s k) with (cycle s k) in R.
 destruct (WalkIqStep.writes _ _);[injection R as <-;reflexivity|exact (IH (DutEdge.previous _ _ _ _ L) Q B R)].
Qed.
Theorem read init env s k t l : DutTrace.legal init env s k -> WalkIqOrigin.source s k=Some t -> 0<=l<8 ->
 instruction (word (cycle s k) 177195) l=instruction (WalkGroup.source (cycle s t)) l.
Proof.
 intros L O B. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (WalkIqRead.read d (cycle s k) H U) as [Q R].
 unfold WalkIqRead.result_word in R. rewrite R. exact (stored _ _ _ _ _ _ _ L Q B O).
Qed.
End IqWordTrace.
