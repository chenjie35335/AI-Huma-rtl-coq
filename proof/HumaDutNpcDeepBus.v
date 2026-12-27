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
Import MatchFtqMask.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutFtqPcBank.
From Huma Require Import HumaDutNpcDeepMask.
Module NpcDeepBus.
Import NpcDeepMask FtqPcBank.
Record stage := Stage { src:link; wm:link; data:link; out:link }.
Fixpoint width (n:nat) := match n with O=>32 | S m => width m + width m end.
Fixpoint fanout x (n:nat) := match n with O=>x | S m =>
  join (width n) (width m) (fanout x m) (fanout x m) end.
Fixpoint copies x (n:nat) := match n with O=>x | S m =>
  parts (copies x m) (copies x m) (width m) (width m) end.
Definition combine p a := VExprBinOp VBinBOr
  (VExprBinOp VBinBAnd (op (wm p)) (fanout (op (data p)) 9))
  (VExprBinOp VBinBAnd (VExprUniOp VUniNeg (op (wm p))) a).
Definition valid p a :=
  atwidth (src p) 256 /\ drives (wm p) 16384 (place (src p)) /\
  atwidth (data p) 32 /\ drives (out p) 16384 (combine p a).
Fixpoint chain ps a :=
  match ps with
  | [] => row_at cells 364 2 = Some (assignment 332181 16384 (VExprCond (node 108082) a vector))
  | p::ps => valid p a /\ chain ps (op (out p)) end.
Local Opaque vector.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation V := (good d st 16384).
Lemma repeat32 x z n : good d st 32 x z -> width n < 2^32 ->
  good d st (width n) (fanout x n) (copies z n).
Proof.
  assert (P:forall n, 0 < width n) by (intro m;induction m;cbn [width];lia).
  intro B. induction n;cbn [width fanout copies];intro W;[exact B|].
  specialize (P n). specialize (IHn ltac:(lia)).
  exact (LoadAddress.combine d st (width n) (width n) _ _ _ _ P ltac:(lia) IHn IHn).
Qed.
Lemma step p a x q i : valid p a -> V a x -> 0<=q<64 -> 0<=i<256 ->
  exists y, V (op (out p)) y /\
    (q<>tail st -> Z.testbit y (i+start q) = Z.testbit x (i+start q)).
Proof.
  intros (S&M&D&Y) X Q I.
  pose proof (wiring _ _ H _ _ _ _ _ _ M ltac:(lia) (shifted _ _ H _ S)) as J.
  pose proof (repeat32 (op (data p)) _ 9 (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(vm_compute;reflexivity)) as K.
  assert (W:0<16384) by lia.
  pose proof (wiring d st H _ _ _ _ _ _ Y W
    (set_bits d st 16384 W _ _ _ _ (clear_bits d st 16384 W _ _ _ _ J K)
      (clear_bits d st 16384 W _ _ _ _ (invert d st 16384 _ _ J) X))) as B.
  eexists. split;[exact B|]. intro N.
  rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by (unfold start;lia).
  rewrite (outside _ _ H _ _ _ S Q I N). reflexivity.
Qed.
Lemma walk ps a x z q i : chain ps a -> V a x -> V vector z -> 0<=q<64 -> 0<=i<256 ->
  MatchFtqEdge.writes st q = false ->
  (q<>tail st -> Z.testbit x (i+start q) = Z.testbit z (i+start q)) ->
  Z.testbit (word st 332181) (i+start q) = Z.testbit z (i+start q).
Proof.
  revert a x. induction ps as [|p ps IH];intros a x C X Z0 Q I F R.
  - pose proof (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
      (tap_bit d st H 108082 360 183 ltac:(vm_compute;auto)) X Z0)) as B.
    rewrite B. unfold MatchFtqEdge.writes,enabled in F. destruct (flag st 108082);[|reflexivity].
    apply R. now apply Z.eqb_neq.
  - destruct (step _ _ _ _ _ (proj1 C) X Q I) as [y [Y K]].
    apply (IH _ _ (proj2 C) Y Z0 Q I F). intro N. rewrite K,R by exact N. reflexivity.
Qed.
End Run.
End NpcDeepBus.
