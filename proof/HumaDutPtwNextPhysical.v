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
From Huma Require Import HumaDutReadZero HumaDutReadRoute HumaDutArbBus HumaDutPtwNextQuery.
Module PtwPhysical.
Definition i_col := Col 104515 32
  [Tap 232183 32 None 846%nat 217%nat;
   Tap 232218 32 None 846%nat 252%nat;
   Tap 232253 32 None 846%nat 287%nat;
   Tap 232288 32 None 846%nat 322%nat;
   Tap 232323 32 None 846%nat 357%nat;
   Tap 232358 32 None 846%nat 392%nat;
   Tap 232393 32 None 846%nat 427%nat;
   Tap 232428 32 None 846%nat 462%nat]
  104500 104505 362532 362533 57%nat 56%nat 95%nat 577%nat 105%nat 110%nat 228%nat 229%nat.
Lemma i_checked : certified i_col.
Proof. certify_column. Qed.
Lemma ff : checked i_col (field it 0).
Proof. certify_ff. Qed.
Lemma prior_leaf old i : (i<8)%nat -> prior old i i_col (field it 0) = bitSlice (fetch old i) 0 32.
Proof. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma selected start env snaps j : DutTrace.legal start env snaps (S j) ->
  word (fst (snaps (S j))) 104515 = bitSlice (fetch (fst (snaps j)) (Slots.slot (env (S j)))) 0 32.
Proof.
  intro L. pose proof (proj2 (Priority.capture _ _ _ _ L _ _ i_checked ff)) as [_ A].
  rewrite prior_leaf in A by exact (proj1 (Slots.on_trace _ _ _ _ L)).
  change (sfind 104515 (fst (snaps (S j))) = Sret (HMapBits (Build_SZ
   (bitSlice (fetch (fst (snaps j)) (Slots.slot (env (S j)))) 0 32) 32 false))) in A.
  unfold word. rewrite A. reflexivity.
Qed.
Import ArbBus.
Definition large := Cat (Wire 10 (Tap 104445 32 (Some 20) 105 107))
                         (Wire 22 (Tap 104617 32 (Some 0) 105 115)).
Definition small := Cat (Wire 20 (Tap 104515 32 (Some 10) 105 110))
                         (Wire 12 (Tap 104617 32 (Some 0) 105 115)).
Lemma valid_l : valid large.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_s : valid small.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma circuit :
  word st 224608 =
  (if flag st 208830 && flag st 224581 then val st small
   else if flag st 224536 then val st large else 0) /\
  flag st 209065 = ((flag st 208830 && flag st 224581) || flag st 224536).
Proof.
  pose proof (tap_bit _ _ H 208830 131 55 ltac:(vm_compute;repeat split)) as T.
  pose proof (tap_bit _ _ H 224536 156 157 ltac:(vm_compute;repeat split)) as X.
  pose proof (tap_bit _ _ H 224581 133 471 ltac:(vm_compute;repeat split)) as Y.
  split.
  - apply (WalkRef.measured _ _ H 224608 161 439 _ ltac:(vm_compute;repeat split)).
    pose proof (WalkRef.drive _ _ H 224539 157 213 224536 (expr large) (RV.lit 32 0) _ _ _
      ltac:(vm_compute;reflexivity) X (evaluate _ _ _ H valid_l) (WalkRef.zero _ _)) as A.
    pose proof (WalkRef.drive _ _ H 224588 160 319 224581 (expr small) (node 224539) _ _ _
      ltac:(vm_compute;reflexivity) Y (evaluate _ _ _ H valid_s) A) as B.
    pose proof (WalkRef.drive _ _ H 224608 161 439 208830 (node 224588) (node 224539) _ _ _
      ltac:(vm_compute;reflexivity) T B A) as C.
    assert (M:forall (x y:bool) (a b:Z), (if x then (if y then a else b) else b) = (if x && y then a else b)) by (intros [] [] a b;reflexivity). rewrite M in C. exact C.
  - pose proof (gate_or _ _ H 209058 157 212 224581 224536 _ _ ltac:(vm_compute;reflexivity) Y X) as W.
    pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 209065 160 318
       208830 209058 224536 _ _ _ ltac:(vm_compute;reflexivity) T W X)) as V.
    destruct (flag st 208830);cbn [andb orb];exact V.
Qed.
Lemma large_exec : flag st 224536 = true -> HumaWalkChecker.dut_descend (word st 104445) = false.
Proof.
  pose proof (tap_bit _ _ H 208995 124 269 ltac:(vm_compute;repeat split)) as A.
  pose proof (PtwGate.field_bit _ _ H PtwGate.rd_i 3 ltac:(vm_compute;repeat split) ltac:(lia)) as B.
  pose proof (PtwGate.both _ _ H (ReadZero.L 209010 129 799) (node 208995)
    (PtwGate.field PtwGate.rd_i 3) _ _ ltac:(vm_compute;reflexivity) A B) as X.
  pose proof (tap_bit _ _ H 224525 133 470 ltac:(vm_compute;repeat split)) as C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H 224536 156 157 224525 209010
     _ _ ltac:(vm_compute;reflexivity) C X)) as V.
  rewrite V,!andb_true_iff. intros [_ [_ Y]].
  change (Z.testbit (word st 104445) 3=true) in Y.
  unfold HumaWalkChecker.dut_descend. rewrite Y,andb_false_r. reflexivity.
Qed.
Theorem translated : enabled_i st=true -> WalkGate.ok st=true ->
   word st 224608 = (if HumaWalkChecker.dut_descend (word st 104445) then val st small else val st large).
Proof.
   intros I. unfold WalkGate.ok. destruct circuit as [A B]. rewrite I,B,A.
   destruct (flag st 208830) eqn:D.
   - pose proof (PtwGate.descent _ _ H true D) as Y.
     change (HumaWalkChecker.dut_descend (word st 104445)=true) in Y. rewrite Y.
     destruct (flag st 224581);[intro;reflexivity|].
     intro F. rewrite (large_exec F) in Y. discriminate.
   - intro F. change (flag st 224536=true) in F. rewrite F,(large_exec F). reflexivity.
Qed.
End Net.
End PtwPhysical.
