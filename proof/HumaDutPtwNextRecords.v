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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutWalkNextPa HumaDutPtwNextQuery HumaDutPtwNextPair HumaDutStqWrite.
Import PtwQuery.
Module PtwRecords.
(* FTQ groups the valid bits first, then the addresses, then the PTEs.
   The lower PTE is not used by the address query. *)
Definition fetch_link f z :=
  bitSlice f 129 130=bitSlice z 129 130 /\
  bitSlice f 128 129=bitSlice z 64 65 /\
  bitSlice f 96 128=bitSlice z 97 129 /\
  bitSlice f 64 96=bitSlice z 32 64 /\
  bitSlice f 32 64=bitSlice z 65 97.
Lemma sub f l h : 0<=l<=h -> h<=130 ->
  bitSlice (StqWrite.cut f 0 130) l h = bitSlice f l h.
Proof.
  intros I J. rewrite StqWrite.cut_zero by lia.
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite <- !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj. intro n.
  destruct (Z_lt_ge_dec n 0);[now rewrite !Z.testbit_neg_r by lia|].
  destruct (Z_lt_ge_dec n (h-l));[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low, !Z.shiftr_spec, Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma via f g z : StqWrite.cut f 0 130=g -> fetch_link g z -> fetch_link f z.
Proof.
  intros <- A. unfold fetch_link in A. rewrite !sub in A by lia. exact A.
Qed.
Definition link old i (b:bool) z :=
  if b then fetch_link (WalkNext.fetch old i) z else WalkNext.data old i=z.
Definition path (snaps:nat->IFF) j i b :=
  let old:=fst (snaps j) in let st:=fst (snaps (S j)) in
  request st b=true ->
  exists t, (S t<=j)%nat /\
    let src:=fst (snaps (S t)) in let z:=PtwAligned.packet src b in
    PtwValid.ready src (cust b)=true /\ matching st b (stored_r src b) (stored_v src b) z /\
    link old i b z.
Definition fetch_result old st i :=
  negb (FetchValid.fault old i) = WalkGate.ok st /\
  (WalkGate.ok st = true -> WalkPa.physical old i = fetch_pa st).
Definition contract (snaps:nat->IFF) j i :=
  path snaps j i false /\ path snaps j i true /\
  fetch_result (fst (snaps j)) (fst (snaps (S j))) i.

Lemma carried old i b z : link old i b z -> from_slot old i b=pte z.
Proof.
  destruct b;cbn [link from_slot].
  - intros (_ & _ & _ & _ & X). exact X.
  - intro X. rewrite X. reflexivity.
Qed.

Section Retirement.
Variables (start:State) (env:nat->State) (snaps:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal start env snaps (S j).
Let old:=fst (snaps j).
Let st:=fst (snaps (S j)).
Let i:=Slots.slot (env (S j)).
Lemma check b : path snaps j i b -> request st b=true ->
  exists z, link old i b z /\ correct st b z.
Proof.
  intros R A. destruct (R A) as (t & K & Ready & Tags & Delivery).
  pose proof (PtwPair.earlier _ _ _ _ L (S t) ltac:(lia)) as Legal.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  eexists. split;[exact Delivery|].
  exact (compare d st b _ _ _ H (aligned _ _ _ _ b Legal Ready) Tags
    (eq_trans (PtwInputs.selected _ _ _ _ b L) (carried _ _ _ _ Delivery))).
Qed.
Theorem records : contract snaps j i -> WalkMode.records old st i.
Proof.
  intros [D [I F]]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  refine (conj _ (conj _ (conj _ (conj _ F)))).
  - intro R. destruct (check false D R) as (z & E & A & B & _).
    change (WalkNext.data old i=z) in E. rewrite E. auto.
  - intro R. destruct (check false D (proj1 (need _ st false H R))) as (z & E & _ & _ & T).
    change (WalkNext.data old i=z) in E. rewrite E. exact (T R).
  - intro R. destruct (check true I R) as (z & (V & _ & P & _) & A & B & _).
    change (iv old i true) with (bitSlice (WalkNext.fetch old i) 129 130 =? 1).
    rewrite V,P,A,B. split;reflexivity.
  - intro R. destruct (check true I (proj1 (need _ st true H R))) as (z & (_ & V & _ & P & _) & _ & _ & T).
    destruct (T R) as [A B].
    change (iv old i false) with (bitSlice (WalkNext.fetch old i) 128 129 =? 1).
    rewrite V,P,A,B. split;reflexivity.
Qed.
End Retirement.
End PtwRecords.
