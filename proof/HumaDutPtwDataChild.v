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
Module PtwDataChild.
Definition data_col := Col 104328 32
  [Tap 232180 32 None 846%nat 214%nat;
   Tap 232215 32 None 846%nat 249%nat;
   Tap 232250 32 None 846%nat 284%nat;
   Tap 232285 32 None 846%nat 319%nat;
   Tap 232320 32 None 846%nat 354%nat;
   Tap 232355 32 None 846%nat 389%nat;
   Tap 232390 32 None 846%nat 424%nat;
   Tap 232425 32 None 846%nat 459%nat]
  104326 104327 362520 362521 57%nat 50%nat 95%nat 571%nat 105%nat 104%nat 216%nat 217%nat.
Lemma data_checked : certified data_col.
Proof. certify_column. Qed.
Lemma ff : checked data_col (field dt 0).
Proof. certify_ff. Qed.
Lemma prior_leaf old i : (i<8)%nat -> prior old i data_col (field dt 0) = bitSlice (data old i) 0 32.
Proof. do 8 (destruct i;[reflexivity|]);lia. Qed.
Lemma selected start env snaps j : DutTrace.legal start env snaps (S j) ->
  word (fst (snaps (S j))) 104328 = bitSlice (data (fst (snaps j)) (Slots.slot (env (S j)))) 0 32.
Proof.
  intro L. pose proof (proj2 (Priority.capture _ _ _ _ L _ _ data_checked ff)) as [_ A].
  rewrite prior_leaf in A by exact (proj1 (Slots.on_trace _ _ _ _ L)).
  change (sfind 104328 (fst (snaps (S j))) = Sret (HMapBits (Build_SZ
   (bitSlice (data (fst (snaps j)) (Slots.slot (env (S j)))) 0 32) 32 false))) in A.
  unfold word. rewrite A. reflexivity.
Qed.
End PtwDataChild.
