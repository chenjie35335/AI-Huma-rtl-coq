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
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutNpcDeepJalPtabRead HumaDutNpcDeepJalPtabGroup HumaDutNpcDeepJalPtabEdge
 HumaDutNpcDeepJalPtabBypass HumaDutNpcDeepJalFifoBase HumaDutWbRobRetained.
Module NpcDeepJalPtabOrigin.
Import MatchFront NpcDeepJalPtabRead NpcDeepJalPtabEdge.
Lemma saved init env s j q t i :
 DutTrace.legal init env s j -> 0<=q<16 -> 0<=i<846 -> PtabFlow.stored s j q=Some t ->
 (t<j)%nat /\ Z.testbit (item (cycle s j) q) i=Z.testbit (NpcDeepJalPtabGroup.source (cycle s t)) i.
Proof.
 induction j as [|j IH];intros L Q I P;[discriminate|].
 unfold cycle. rewrite (edge _ _ _ _ _ _ L Q I).
 cbn [PtabFlow.stored] in P. unfold group.
 change ((if writes (fst (s j)) q then Some j else PtabFlow.stored s j q)=Some t) in P.
 destruct (writes (fst (s j)) q).
 - inversion P. split;[lia|reflexivity].
 - destruct (IH (DutEdge.previous _ _ _ _ L) Q I P) as [A B]. split;[lia|exact B].
Qed.
Lemma recovered init env s j q t :
 DutTrace.legal init env s j -> 0<=q<16 -> PtabFlow.stored s j q=Some t ->
 StqWrite.cut (item (cycle s j) q) 206 32=word (cycle s t) 262235.
Proof.
 intros L Q O. pose proof (proj1 (saved _ _ _ _ _ _ 0 L Q ltac:(lia) O)) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
 rewrite <- (NpcDeepJalPtabGroup.field_pc d (cycle s t) H).
 unfold StqWrite.cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
 replace (206+32-206) with 32 by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
 apply Z.bits_inj'. intros i I. destruct (Z_lt_ge_dec i 32).
 - rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec by lia. exact (proj2 (saved _ _ _ _ _ t (i+206) L Q ltac:(lia) O)).
 - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Theorem pc init env s k p: DutTrace.legal init env s k -> PtabFlow.source s k=Some p ->
 NpcDeepJalFifoBase.fetch (cycle s k)=word (cycle s p) 262235.
Proof.
 intros L P. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepJalPtabBypass.read_pc d (cycle s k) H U) as [Q T].
 rewrite T. unfold PtabFlow.source in P. cbv zeta in P.
 destruct (PtabCount.size (cycle s k)=?0).
 - destruct (PtabCount.push _);[inversion P;reflexivity|discriminate].
 - exact (recovered _ _ _ _ _ _ L Q P).
Qed.
End NpcDeepJalPtabOrigin.
