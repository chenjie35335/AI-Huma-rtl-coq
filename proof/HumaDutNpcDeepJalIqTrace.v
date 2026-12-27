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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqRead HumaDutNpcDeepJalIqMask HumaDutNpcDeepJalIqGroup HumaDutNpcDeepJalIqFan.
From Huma Require Import HumaDutNpcDeepJalIqBus HumaDutMatchFtqEdge HumaDutStq HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin.
Import NpcDeepJalIqBus NpcDeepJalIqMask NpcDeepJalIqGroup NpcDeepJalIqFan NpcDeepJalIqRead.
From Huma Require Import HumaDutNpcDeepJalIqEdge.
Module NpcDeepJalIqTrace.
Import NpcDeepJalIqEdge WalkIqOrigin.
Lemma saved init env s j q t i :
 DutTrace.legal init env s j -> 0<=q<16 -> 0<=i<617 -> producer s j q=Some t ->
 Z.testbit (item (cycle s j) q) i=Z.testbit (NpcDeepJalIqGroup.source (cycle s t)) i.
Proof.
 induction j as [|j IH];intros L Q I P;[discriminate|].
 unfold cycle. rewrite (edge _ _ _ _ _ _ L Q I).
 cbn [producer] in P. unfold group.
 change (WalkIqStep.writes (cycle s j) q) with (writes (fst (s j)) q) in P.
 destruct (writes (fst (s j)) q);[inversion P;reflexivity|exact (IH (DutEdge.previous _ _ _ _ L) Q I P)].
Qed.
Lemma recovered init env s j t a w :
 DutTrace.legal init env s j -> source s j=Some t -> 0<=a -> 0<w -> a+w<=617 ->
 StqWrite.cut (word (cycle s j) 160399) a w=StqWrite.cut (NpcDeepJalIqGroup.source (cycle s t)) a w.
Proof.
 intros L O A W B. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepJalIqRead.read d (cycle s j) H U) as [Q E].
 unfold result_word in E. rewrite E. unfold StqWrite.cut. rewrite !bitSlice_alt by lia.
 unfold bitSlice'. replace (a+w-a) with w by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
 apply Z.bits_inj'. intros i I. destruct (Z_lt_ge_dec i w).
 - rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec by lia. exact (saved _ _ _ _ _ t (i+a) L Q ltac:(lia) O).
 - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
End NpcDeepJalIqTrace.
