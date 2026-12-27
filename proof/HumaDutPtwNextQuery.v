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
Module PtwQuery.
Definition vp st (b:bool) := if b then word st 104617 else word st 212615.
Definition index st b (upper:bool) := if upper then bitSlice (vp st b) 22 32 else bitSlice (vp st b) 12 22.
Definition base st b (upper:bool) := if upper then bitSlice (word st 232800) 0 20
  else bitSlice (root_word st b) 10 30.
Lemma parts_add a b w n : 0<=w -> 0<=n -> 0<=a<2^w -> 0<=b<2^n ->
  parts a b w n = a * 2^n + b.
Proof.
  intros W N A B. unfold parts. rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ B).
  assert (D:Z.land (Z.shiftl a n) b = 0).
  { apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.bits_0.
    destruct (Z.lt_ge_cases i n).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - rewrite <- (Z.mod_small _ _ B),Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor, <- Z.add_nocarry_lxor by exact D.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
Lemma formula st b u : address st b u = (base st b u * 1024 + index st b u)*4.
Proof.
  assert (A:0<=base st b u<2^20) by (unfold base;destruct u;[exact (bitSlice_bounds 0 20 _)|exact (bitSlice_bounds 10 30 _)]).
  assert (B:0<=index st b u<2^10) by (unfold index;destruct u;[exact (bitSlice_bounds 22 32 _)|exact (bitSlice_bounds 12 22 _)]).
  replace (address st b u) with (parts (base st b u) (parts (index st b u) 0 10 2) 20 12)
    by (destruct b,u;reflexivity).
  rewrite (parts_add _ 0 10 2 ltac:(lia) ltac:(lia) B ltac:(lia)),
    (parts_add _ (index st b u * 2^2 + 0) 20 12 ltac:(lia) ltac:(lia) A ltac:(lia)). lia.
Qed.
Definition request st (b:bool) := if b then enabled_i st else ask_d st.
Definition child st (b:bool) := if b then ask_i0 st else ask_d0 st.
Lemma need d st b : observed d st -> child st b=true ->
  request st b=true /\ HumaWalkChecker.dut_descend (root_word st b)=true.
Proof.
  intros H C. split;[|apply (PtwGate.descent _ _ H)].
  all: destruct b;unfold child,request,ask_i0,ask_d0,ask_d in *;rewrite !andb_true_iff in *;tauto.
Qed.
Definition matching st b r v z :=
  r=bitSlice (word st 232800) 0 20 /\
  v/1024=index st b true /\
  (HumaWalkChecker.dut_descend (pte z)=true -> v mod 1024=index st b false).
Definition correct st b z :=
  bitSlice z 129 130=1 /\ bitSlice z 97 129=address st b true /\
  (child st b=true -> bitSlice z 64 65=1 /\ bitSlice z 32 64=address st b false).
Lemma compare d st b z r v :
  observed d st -> consistent z r v -> matching st b r v z -> root_word st b=pte z ->
  correct st b z.
Proof.
  intros H (V & A & B & T) (R & I & J) X. split;[exact V|].
  split.
  - rewrite formula,A,R,I. reflexivity.
  - intro C. pose proof (proj2 (need _ _ _ H C)) as G. rewrite X in G.
    split;[rewrite B,G;reflexivity|].
    rewrite formula,(T G),(J G). unfold base. rewrite X,bitSlice_alt by lia. reflexivity.
Qed.
End PtwQuery.
