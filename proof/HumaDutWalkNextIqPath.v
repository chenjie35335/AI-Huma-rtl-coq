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
From Huma Require Import HumaDutWalkNextIqBus HumaDutWalkNextIqStep
  HumaDutMatchDiagTrace HumaDutStqWrite.
Module WalkIqPath.
Inductive kind := Addr0 | Addr1 | Data0 | Data1 | Valid.
Definition bits f := match f with Valid=>2 | _=>32 end.
Definition pos f := match f with Addr0=>64 | Addr1=>96 | Data0=>0 | Data1=>32 | Valid=>128 end.
Definition delta f := match f with Addr0=> -7 | Addr1=> -6 | Data0=> -5 | Data1=> -4 | Valid=> -3 end.
Definition view x f := bitSlice x (pos f) (pos f+bits f).
Definition count (iq:bool) := if iq then 16%nat else 64%nat.
Definition base (iq:bool) := if iq then WalkIq.base else MatchFtq.base.
Definition item (iq:bool) := if iq then WalkIq.item else MatchFtq.item.
Definition start (iq:bool) := if iq then WalkIq.start else MatchFtq.start.
Definition data (iq:bool) := if iq then WalkIqBus.data else MatchFtqBus.data.
Definition group (iq:bool) := if iq then WalkIqStep.group else MatchDiagTrace.group.
Definition which iq q f := base iq q + delta f.
Definition ff iq q f := let k:=which iq q f in
  if k <? 233322 then Tap k (bits f) None 846 (Z.to_nat (k-231966))
  else Tap k (bits f) None 847 (Z.to_nat (k-233322)).
Definition update iq q f := let off:=Some (pos f+start iq q) in
  if iq then Tap 329274 7152 off 804 364 else Tap 329271 28608 off 362 0.
Definition target iq q f := Some (RV.Eqn (which iq q f) (bits f) true None
  (RV.resize (bits f) (tap_expr (bits f) (update iq q f)))).
Definition actual (fn:nat -> nat -> option RV.equation) iq q f :=
  fn (Bus.page (ff iq q f)) (Bus.index (ff iq q f)).
Definition lanes (fn:bool->Z->kind->option RV.equation) iq f :=
  map (fun n=>fn iq (Z.of_nat n) f) (seq 0 (count iq)).
Lemma writes iq f : lanes (actual (row_at cells)) iq f = lanes target iq f.
Proof.
  set (cached := let a:=StqPack.bank 846 in let b:=StqPack.bank 847 in
    fun p n => nth_error (if Nat.eqb p 846 then a else b) n).
  transitivity (lanes (actual cached) iq f).
  - unfold lanes. apply map_ext. intro i.
    unfold cached,actual,ff. destruct (which _ _ _ <? _);cbn [Bus.page Bus.index Nat.eqb];
      unfold StqPack.bank,row_at;
      match goal with |- context[nth_error cells ?p] =>
      destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];try reflexivity;
      match goal with |- context[nth_error [] ?n] => destruct n; reflexivity end end.
  - destruct iq,f;vm_compute;reflexivity.
Qed.
Lemma range f : 0<bits f /\ 0<=pos f /\ pos f+bits f<=130.
Proof. destruct f;cbn [pos bits];lia. Qed.
Lemma fix_width iq q f : Capture.shifted (bits f) (update iq q f)=false.
Proof. destruct iq,f;reflexivity. Qed.
Lemma checked iq q f : 0<=q<Z.of_nat (count iq) ->
   Capture.ff (bits f) (ff iq q f) (update iq q f).
Proof.
  intro Q. pose proof (writes iq f) as E.
  apply (f_equal (fun l=>nth_error l (Z.to_nat q))) in E. unfold lanes in E. cbv beta in E.
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat q) (count iq)) ltac:(lia)) in E.
  cbn [option_map Nat.add] in E. rewrite Z2Nat.id in E by lia. apply MatchFtqLatch.Some_inj in E.
  assert (K : key (ff iq q f) = which iq q f /\ offset (ff iq q f) = None).
  { unfold ff. destruct (which _ _ _ <? _);split;reflexivity. }
  pose proof (range f). unfold Capture.ff,Capture.len,Capture.rhs. rewrite fix_width. split;[exact (proj2 K)|]. split;[lia|]. split.
  - destruct iq;unfold proper,update;cbn [size key offset Bus.page Bus.index];
    (split;[vm_compute;auto|unfold start,MatchFtq.start,WalkIq.start;cbn [count] in Q;lia]).
  - rewrite (proj1 K). exact E.
Qed.
Definition layout (iq:bool) f q := (if iq then WalkIq.field_at else MatchFtq.field_at) q (pos f) (delta f) (bits f).
Lemma verify iq f : forallb (fun n=>layout iq f (Z.of_nat n)) (seq 0 (count iq)) = true.
Proof. destruct iq,f;vm_compute;reflexivity. Qed.
Definition saved st iq q f := word st (which iq q f) mod 2^(bits f).
Lemma read st iq q f : 0<=q<Z.of_nat (count iq) -> view (item iq st q) f = saved st iq q f.
Proof.
  intro Q. pose proof (proj1 (forallb_forall _ _) (verify iq f) (Z.to_nat q)
    (proj2 (in_seq (count iq) 0 (Z.to_nat q)) ltac:(lia))) as E.
  cbv beta in E. rewrite Z2Nat.id in E by lia. pose proof (range f).
  destruct iq.
  - exact (WalkIq.field_value _ _ _ _ _ (bits f) Q E ltac:(lia) ltac:(lia)).
  - exact (MatchFtq.field_value _ _ _ _ _ (bits f) Q E ltac:(lia) ltac:(lia)).
Qed.
End WalkIqPath.
