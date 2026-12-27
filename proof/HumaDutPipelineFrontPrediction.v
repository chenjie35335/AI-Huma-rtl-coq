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
From Huma Require Import HumaDutNpcDeepJalPtabOrigin HumaDutCsrIrq HumaDutReadRoute.
Module PipelineFrontPrediction.
Import MatchFront NpcDeepJalPtabRead NpcDeepJalPtabGroup.
Definition fin st:=StqWrite.cut (word st 279470) 37 32.
Definition next st:=StqWrite.cut (word st 172939) 0 32.
Lemma field_next d st:observed d st -> StqWrite.cut (source st) 0 32=fin st.
Proof.
 intro H. exact (ArbBus.slice _ _ group 0 32 (Some (Tap 279470 76 (Some 37) 307 42)) H
 group_valid ltac:(lia) ltac:(lia) ltac:(rewrite size_group;lia) ltac:(vm_compute;reflexivity)).
Qed.
Lemma read_next d st : observed d st -> routed d st ->
 0<=head st<16 /\ next st=
  if PtabCount.size st=?0 then fin st else StqWrite.cut (item st (head st)) 0 32.
Proof.
 intros H U. destruct (NpcDeepJalPtabRead.read _ _ H U) as [Q T]. split;[exact Q|].
 pose proof (ArbBus.evaluate d st _ H group_valid) as G. rewrite size_group in G.
 pose proof (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ NpcDeepJalPtabBypass.circuit ltac:(lia)
   (PtabCount.empty _ _ H) G (PhysicalPc.get d st H 172938 846 106 166 ltac:(vm_compute;auto)))) as M.
 unfold result_word in T. unfold next. rewrite M,T. destruct (PtabCount.size st=?0).
 - exact (field_next _ _ H).
 - reflexivity.
Qed.
Import NpcDeepJalPtabOrigin.
Lemma recovered_next init env s j q t :
 DutTrace.legal init env s j -> 0<=q<16 -> PtabFlow.stored s j q=Some t ->
 StqWrite.cut (item (cycle s j) q) 0 32=fin (cycle s t).
Proof.
 intros L Q O. pose proof (proj1 (saved _ _ _ _ _ _ 0 L Q ltac:(lia) O)) as P.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
 rewrite <- (field_next d (cycle s t) H).
 unfold StqWrite.cut. rewrite !bitSlice_alt by lia. unfold bitSlice'.
 replace (0+32-0) with 32 by lia. rewrite <- !Z.shiftr_div_pow2 by lia.
 apply Z.bits_inj'. intros i I. destruct (Z_lt_ge_dec i 32).
 - rewrite !Z.mod_pow2_bits_low,!Z.shiftr_spec by lia. exact (proj2 (saved _ _ _ _ _ t (i+0) L Q ltac:(lia) O)).
 - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Lemma predicted init env s k p: DutTrace.legal init env s k -> PtabFlow.source s k=Some p ->
 next (cycle s k)=fin (cycle s p).
Proof.
 intros L P. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (read_next d (cycle s k) H U) as [Q T].
 rewrite T. unfold PtabFlow.source in P. cbv zeta in P.
 destruct (PtabCount.size (cycle s k)=?0).
 - destruct (PtabCount.push _);[inversion P;reflexivity|discriminate].
 - exact (recovered_next _ _ _ _ _ _ L Q P).
Qed.

Lemma compare d st k p n a b x y : observed d st ->
 row_at cells p n=Some (assignment k 1 (VExprBinOp VBinNEq a b)) ->
 good d st 32 a x -> good d st 32 b y ->
 flag st k=negb (x=?y).
Proof.
 intros H T [X A] [Y C]. apply (ReadRoute.bit_value d st).
 apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
 change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^32) =? (y mod 2^32))) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?y)))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x=?y);reflexivity.
Qed.
Theorem target init env s k p :
 DutTrace.legal init env s k -> PtabFlow.source s k=Some p -> flag (cycle s k) 173009=false ->
 word (cycle s k) 277363=StqWrite.cut (word (cycle s p) 279470) 37 32.
Proof.
 intros L P C. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=cycle s k) in *.
 pose proof (compare d st 173009 360 177 _ _ (next st) (word st 277363) H
   ltac:(exact (eq_refl : row_at cells 360 177=Some (assignment 173009 1
   (VExprBinOp VBinNEq (tap_expr 32 (Tap 172939 846 (Some 0) 310 114)) (node 277363)))))
   (good_tap d st H 32 (Tap 172939 846 (Some 0) 310 114) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))
   (PhysicalPc.get d st H 277363 32 359 174 ltac:(vm_compute;auto))) as T.
 rewrite C in T. symmetry in T. apply negb_false_iff,Z.eqb_eq in T.
 exact (eq_trans (eq_sym T) (predicted _ _ _ _ _ L P)).
Qed.
Lemma unchanged d st:observed d st -> PtabCount.push st=true -> flag st 168218=false ->
 StqWrite.cut (word st 279470) 37 32=word st 262254.
Proof.
 intros H P C.
 pose proof (compare d st 168206 310 109 (tap_expr 32 (Tap 279470 76 (Some 37) 307 42)) (node 262254) (fin st) (word st 262254) H
   ltac:(vm_compute;reflexivity)
   (good_tap d st H 32 (Tap 279470 76 (Some 37) 307 42) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))
   (PhysicalPc.get d st H 262254 32 867 444 ltac:(vm_compute;auto))) as T.
 pose proof (tap_bit d st H 168205 96 139 ltac:(vm_compute;auto)) as X168205.
 pose proof (tap_bit d st H 158765 57 318 ltac:(vm_compute;auto)) as X158765.
 pose proof (tap_bit d st H 168206 310 109 ltac:(vm_compute;auto)) as X168206.
 pose proof (tap_bit d st H 168207 196 130 ltac:(vm_compute;auto)) as X168207.
 pose proof (tap_bit d st H 168209 310 110 ltac:(vm_compute;auto)) as X168209.
 pose proof (tap_bit d st H 168211 310 111 ltac:(vm_compute;auto)) as X168211.
 pose proof (tap_bit d st H 168216 318 753 ltac:(vm_compute;auto)) as X168216.
 pose proof (CsrIrq.land d st H 158766 105 632 168205 158765 _ _ ltac:(vm_compute;reflexivity) X168205 X158765) as X158766.
 pose proof (CsrIrq.lor d st H 168208 318 752 168206 168207 _ _ ltac:(vm_compute;reflexivity) X168206 X168207) as X168208.
 pose proof (CsrIrq.lor d st H 168210 323 593 168208 168209 _ _ ltac:(vm_compute;reflexivity) X168208 X168209) as X168210.
 pose proof (CsrIrq.lor d st H 168212 325 861 168210 168211 _ _ ltac:(vm_compute;reflexivity) X168210 X168211) as X168212.
 pose proof (CsrIrq.lor d st H 168217 330 423 168212 168216 _ _ ltac:(vm_compute;reflexivity) X168212 X168216) as X168217.
 pose proof (CsrIrq.land d st H 168218 335 492 168205 168217 _ _ ltac:(vm_compute;reflexivity) X168205 X168217) as X168218.

 unfold PtabCount.push in P. rewrite (ReadRoute.bit_value _ _ _ _ X158766),andb_true_iff in P.
 rewrite (ReadRoute.bit_value _ _ _ _ X168218),(proj1 P),andb_true_l,!orb_false_iff,T,negb_false_iff,Z.eqb_eq in C.
 tauto.
Qed.
End PipelineFrontPrediction.
