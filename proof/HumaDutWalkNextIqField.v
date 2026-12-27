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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.

From Huma Require Import HumaDutWalkNextIqArray HumaDutMatchDiagField.
Import MatchDiagField WalkIq.
Module WalkIqField.
Definition which q f := base q + delta f.
Definition ff q f := let k:=which q f in
  if k <? 233322 then Tap k (bits f) None 846 (Z.to_nat (k-231966))
  else Tap k (bits f) None 847 (Z.to_nat (k-233322)).
Definition update q f := Tap 329274 7152 (Some (pos f+start q)) 804 364.
Definition target q f := Some (RV.Eqn (which q f) (bits f) true None
  (RV.resize (bits f) (tap_expr (bits f) (update q f)))).
Definition actual (fn:nat -> nat -> option RV.equation) q f :=
  fn (Bus.page (ff q f)) (Bus.index (ff q f)).
Definition lanes (fn:Z->kind->option RV.equation) f := map (fun n=>fn (Z.of_nat n) f) (seq 0 16).
Lemma writes f : lanes (actual (row_at cells)) f = lanes target f.
Proof.
  set (cached := let a:=StqPack.bank 846 in let b:=StqPack.bank 847 in
    fun p n => nth_error (if Nat.eqb p 846 then a else b) n).
  transitivity (lanes (actual cached) f).
  - unfold lanes. apply map_ext. intro i.
    unfold cached,actual,ff. destruct (which _ _ <? _);cbn [Bus.page Bus.index Nat.eqb];
      unfold StqPack.bank,row_at;
      match goal with |- context[nth_error cells ?p] =>
      destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];try reflexivity;
      match goal with |- context[nth_error [] ?n] => destruct n; reflexivity end end.
  - destruct f;vm_compute;reflexivity.
Qed.
Lemma range f : 0<bits f /\ 0<=pos f /\ pos f+bits f<=447.
Proof. destruct f;cbn [pos bits];lia. Qed.
Lemma fix_width q f : Capture.shifted (bits f) (update q f) = false.
Proof. destruct f;reflexivity. Qed.
Lemma checked q f : 0<=q<16 -> Capture.ff (bits f) (ff q f) (update q f).
Proof.
  intro Q. pose proof (writes f) as E.
  apply (f_equal (fun l=>nth_error l (Z.to_nat q))) in E. unfold lanes in E. cbv beta in E.
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat q) 16) ltac:(lia)) in E.
  cbn [option_map Nat.add] in E. rewrite Z2Nat.id in E by lia. apply MatchFtqLatch.Some_inj in E.
  assert (K : key (ff q f) = which q f /\ offset (ff q f) = None).
  { unfold ff. destruct (which _ _ <? _);split;reflexivity. }
  pose proof (range f). unfold Capture.ff,Capture.len,Capture.rhs. rewrite fix_width. split;[exact (proj2 K)|]. split;[lia|]. split.
  - unfold proper,update. cbn [size key offset Bus.page Bus.index].
    split;[vm_compute;auto|]. unfold start. lia.
  - rewrite (proj1 K). exact E.
Qed.
Definition layout f q := field_at q (pos f) (delta f) (bits f).
Lemma verify f : forallb (fun n=>layout f (Z.of_nat n)) (seq 0 16) = true.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma field q f : 0<=q<16 -> layout f q=true.
Proof.
  intro Q. pose proof (proj1 (forallb_forall _ _) (verify f) (Z.to_nat q)
    (proj2 (in_seq 16 0 (Z.to_nat q)) ltac:(lia))) as E.
  cbv beta in E. now rewrite Z2Nat.id in E by lia.
Qed.
Definition saved st q f := word st (which q f) mod 2^(bits f).
Theorem read st q f : 0<=q<16 ->
  bitSlice (item st q) (pos f) (pos f+bits f) = saved st q f.
Proof.
  intro Q. pose proof (range f).
  exact (field_value _ _ _ _ _ (bits f) Q (field _ f Q) ltac:(lia) ltac:(lia)).
Qed.

End WalkIqField.
