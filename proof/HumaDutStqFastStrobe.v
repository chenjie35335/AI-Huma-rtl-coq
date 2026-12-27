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
From Huma Require Import HumaDutStqFastPins.
Import StqFastPins.
From Huma Require Import HumaDutStqFastMask.
Module StqFastStrobe.
Lemma narrow st t o w : 0<=o -> 0<=w<=32 ->
 pick st w (Stq.field (entry t) o) = pick st 32 (Stq.field (entry t) o) mod 2^w.
Proof.
 intros O W. cbv [pick Stq.field offset key]. rewrite !bitSlice_alt by lia.
 unfold bitSlice'. replace (o+w-o) with w by lia. replace (o+32-o) with 32 by lia.
 symmetry. apply Z.mod_mod_divide. exists (2^(32-w)).
 rewrite <- Z.pow_add_r by lia. f_equal;lia.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Lemma slice t o w : valid t -> 0<w<=32 -> 0<=o -> o+32<=166 ->
 ev d st (sl (entry t) o w) = value w (pick st 32 (Stq.field (entry t) o) mod 2^w).
Proof.
 intros [V _] W O N.
 assert (T:proper w (Stq.field (entry t) o)).
 { split;[exact V|change (0 <= o /\ o+w <=166 /\ 166<2^32);lia]. }
 rewrite <- narrow by lia. exact (proj2 (good_tap _ _ H w _ ltac:(lia) T)).
Qed.
Lemma offset t : valid t ->
 ev d st (sl (entry t) 87 2) = value 2 (addr st t mod 4).
Proof. intro V. exact (slice _ 87 2 V ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Lemma pos t : addr st t mod 4 = 0 \/ addr st t mod 4 = 1 \/ addr st t mod 4 = 2 \/ addr st t mod 4 = 3.
Proof. pose proof (Z.mod_pos_bound (addr st t) 4 ltac:(lia)). lia. Qed.
Lemma stub t l m : valid t ->
 Stq.drives l 5 (StqFastPins.shift 5 (RV.lit 5 m) (sl (entry t) 87 2)) ->
 (m=1 \/ m=3) -> rd d st (id l) = value 5 (Z.shiftl m (addr st t mod 4)).
Proof.
 intros V D M. pose proof (offset _ V) as A. pose proof (pos t) as O.
 apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,StqFastPins.shift in *. cbn [evalExpr sfbits]. rewrite A.
 destruct M as [->| ->],O as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma strobe_value t p : valid t -> verified t p ->
 rd d st (id (strobe p)) = value 5 (HumaStore.strb (sizecode st t) (addr st t mod 4)).
Proof.
 intros V P. destruct (StqFastMask.decode _ _ H U _ _ V P) as (C & X & Y & Z & _).
 destruct P as (_ & A & F & _ & _ & I & _ & D & _).
 destruct (U _ _ _ I) as [u R]. pose proof (stub _ _ _ V A (or_introl eq_refl)) as B.
 pose proof (stub _ _ _ V F (or_intror eq_refl)) as G.
 apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold PhysicalGuard.read in X,Y,Z. unfold rd in B,G,R.
 unfold ev,RV.resize,sel3,Stq.ref,join,node,RV.cast. cbn [evalExpr sfbits].
 rewrite X,Y,Z,R,B,G. pose proof (pos t) as O.
 destruct C as [->|[->|[->| ->]]],O as [->|[->|[->| ->]]];reflexivity.
Qed.
End Circuit.
End StqFastStrobe.
