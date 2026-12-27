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

Module NpcDeepJalWriteBus.
Section Bus.
Variable w : Z.
Variable packet:RV.expr.
Fixpoint width (n:nat) := match n with O=>w | S m => width m + width m end.
Fixpoint fanout (n:nat) := match n with O=>packet | S m =>
  join (width n) (width m) (fanout m) (fanout m) end.
Fixpoint copies x (n:nat) := match n with O=>x | S m =>
  parts (copies x m) (copies x m) (width m) (width m) end.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma outputs x n : 0<w -> G w packet x -> width n < 2^32 ->
 G (width n) (fanout n) (copies x n).
Proof.
 intros W A. assert (P:forall n, 0 < width n) by (intro m;induction m;cbn [width];lia).
 induction n;cbn [width fanout copies];intro B;[exact A|].
 specialize (P n). specialize (IHn ltac:(lia)).
 exact (LoadAddress.combine d st (width n) (width n) _ _ _ _ P ltac:(lia) IHn IHn).
Qed.
Definition combine m t:=VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (node m) (fanout 6))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (node m)) (expr t)).
Definition updated x m t := Z.lor (Z.land (word st m) (copies x 6))
  (Z.land (2^(64*w)-1-word st m) (pack st t)).
Definition data x m t := if enabled st then updated x m t else pack st t.
Lemma bus x m t y p n z a b :
 0<w -> width 6<2^32 -> ok t -> size t=64*w ->
 G w packet x -> G (64*w) (node m) (word st m) ->
 row_at cells p n=Some (assignment y (64*w) (combine m t)) ->
 row_at cells a b=Some (assignment z (64*w) (VExprCond (node 108082) (node y) (expr t))) ->
 word st z=data x m t.
Proof.
 intros W B T S0 X M F L.
 pose proof (PclenBus.contents _ _ H _ T) as C. rewrite S0 in C.
 pose proof (outputs x 6 W X B) as D. replace (width 6) with (64*w) in D by (cbn [width];lia).
 assert (W0:0<64*w) by lia.
 pose proof (wiring d st H _ _ _ _ _ _ F W0
    (set_bits d st _ W0 _ _ _ _ (clear_bits d st _ W0 _ _ _ _ M D) (clear_bits d st _ W0 _ _ _ _ (invert d st _ _ _ M) C))) as R.
 exact (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ L W0
    (tap_bit d st H 108082 360 183 ltac:(vm_compute;auto)) R C)).
Qed.
End Bus.
Definition packet := (join 8 4 (join 4 2 (join 2 1 (node 173593) (node 173583)) (join 2 1 (node 173572) (node 173562))) (join 4 2 (join 2 1 (node 173551) (node 173541)) (join 2 1 (node 173530) (node 173520)))).
Definition payload st := (parts (parts (parts (word st 173593) (word st 173583) 1 1) (parts (word st 173572) (word st 173562) 1 1) 2 2) (parts (parts (word st 173551) (word st 173541) 1 1) (parts (word st 173530) (word st 173520) 1 1) 2 2) 4 4).

Lemma bits d st : observed d st -> good d st 8 packet (payload st).
Proof.
  intros H. 
  unfold packet,payload.
    pose proof (good_tap _ _ H 1 (Tap 173593 1 None 327 5) ltac:(lia) ltac:(vm_compute;auto)) as T0.
    pose proof (good_tap _ _ H 1 (Tap 173583 1 None 327 7) ltac:(lia) ltac:(vm_compute;auto)) as T1.
    pose proof (good_tap _ _ H 1 (Tap 173572 1 None 327 9) ltac:(lia) ltac:(vm_compute;auto)) as T2.
    pose proof (good_tap _ _ H 1 (Tap 173562 1 None 327 11) ltac:(lia) ltac:(vm_compute;auto)) as T3.
    pose proof (good_tap _ _ H 1 (Tap 173551 1 None 327 13) ltac:(lia) ltac:(vm_compute;auto)) as T4.
    pose proof (good_tap _ _ H 1 (Tap 173541 1 None 327 15) ltac:(lia) ltac:(vm_compute;auto)) as T5.
    pose proof (good_tap _ _ H 1 (Tap 173530 1 None 327 17) ltac:(lia) ltac:(vm_compute;auto)) as T6.
    pose proof (good_tap _ _ H 1 (Tap 173520 1 None 327 22) ltac:(lia) ltac:(vm_compute;auto)) as T7.
    assert (C:forall w, 0<w<2^32 -> forall a b x y,
      good d st w a x -> good d st w b y -> good d st (w+w) (join (w+w) w a b) (parts x y w w)).
    { intros. eapply LoadAddress.combine;eauto;lia. }
    exact (C 4 ltac:(lia) _ _ _ _
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T0 T1) (C 1 ltac:(lia) _ _ _ _ T2 T3))
      (C 2 ltac:(lia) _ _ _ _ (C 1 ltac:(lia) _ _ _ _ T4 T5) (C 1 ltac:(lia) _ _ _ _ T6 T7))).

Qed.
Theorem direction d st : observed d st -> word st 332180=data 8 st (payload st) 131563 NpcDeepJalDirection.array.
Proof.
 intro H. exact (bus 8 packet _ _ H _ _ _ 131548 332 9 332180 364 1 ltac:(lia)
   ltac:(vm_compute;reflexivity) NpcDeepJalDirection.registers eq_refl (bits _ _ H)
   (PhysicalPc.get d st H 131563 512 109 922 ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
Qed.
Theorem target d st : observed d st -> word st 332178=data 32 st (word st 173600) 131592 NpcDeepJalTarget.array.
Proof.
 intro H. exact (bus 32 (node 173600) _ _ H _ _ _ 131593 365 326 332178 378 395 ltac:(lia)
   ltac:(vm_compute;reflexivity) NpcDeepJalTarget.registers eq_refl
   (PhysicalPc.get d st H 173600 32 361 16 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 131592 2048 109 923 ltac:(vm_compute;auto))
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)).
Qed.
End NpcDeepJalWriteBus.
