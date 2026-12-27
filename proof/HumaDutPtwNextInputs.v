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
Module PtwInputs.
Definition root_word st (ins:bool) := if ins then word st 104445 else word st 104268.
Definition from_slot old i (ins:bool) :=
  if ins then bitSlice (fetch old i) 32 64 else bitSlice (data old i) 65 97.
Definition d_col := Col 104268 32
  [Tap 232179 32 None 846%nat 213%nat;
   Tap 232214 32 None 846%nat 248%nat;
   Tap 232249 32 None 846%nat 283%nat;
   Tap 232284 32 None 846%nat 318%nat;
   Tap 232319 32 None 846%nat 353%nat;
   Tap 232354 32 None 846%nat 388%nat;
   Tap 232389 32 None 846%nat 423%nat;
   Tap 232424 32 None 846%nat 458%nat]
  104266 104267 362514 362515 57%nat 47%nat 95%nat 568%nat 105%nat 101%nat 210%nat 211%nat.
Lemma d_checked : certified d_col.
Proof. certify_column. Qed.
Definition i_col := Col 104445 32
  [Tap 232182 32 None 846%nat 216%nat;
   Tap 232217 32 None 846%nat 251%nat;
   Tap 232252 32 None 846%nat 286%nat;
   Tap 232287 32 None 846%nat 321%nat;
   Tap 232322 32 None 846%nat 356%nat;
   Tap 232357 32 None 846%nat 391%nat;
   Tap 232392 32 None 846%nat 426%nat;
   Tap 232427 32 None 846%nat 461%nat]
  104437 104440 362526 362527 57%nat 53%nat 95%nat 574%nat 105%nat 107%nat 222%nat 223%nat.
Lemma i_checked : certified i_col.
Proof. certify_column. Qed.
Definition col (b:bool) := if b then i_col else d_col.
Definition samples (b:bool) := if b then field it 32 else field dt 65.
Lemma certified_col b : certified (col b).
Proof. destruct b;[exact i_checked|exact d_checked]. Qed.
Lemma ff_col b : checked (col b) (samples b).
Proof. destruct b; certify_ff. Qed.
Lemma read_col old i b : (i<8)%nat -> prior old i (col b) (samples b)=from_slot old i b.
Proof. destruct b;do 8 (destruct i;[reflexivity|]);lia. Qed.
Theorem selected start env snaps j b :
  DutTrace.legal start env snaps (S j) ->
  root_word (fst (snaps (S j))) b=from_slot (fst (snaps j)) (Slots.slot (env (S j))) b.
Proof.
  intro L. pose proof (proj2 (Priority.capture _ _ _ _ L _ _ (certified_col b) (ff_col b))) as [_ A].
  rewrite read_col in A by exact (proj1 (Slots.on_trace _ _ _ _ L)).
  replace (root_word (fst (snaps (S j))) b) with (word (fst (snaps (S j))) (out_id (col b))) by (destruct b;reflexivity).
  change (sfind (out_id (col b)) (fst (snaps (S j))) = Sret (HMapBits (Build_SZ (from_slot (fst (snaps j)) (Slots.slot (env (S j))) b) (Bus.width (col b)) false))) in A.
  unfold word. rewrite A. reflexivity.
Qed.
End PtwInputs.
