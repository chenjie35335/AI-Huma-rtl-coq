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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutStqPack HumaDutStqUpdate.
From Huma Require Import HumaDutWalkNextIqArray.
Import WalkIq.
Module IqWord.
Definition row q l :=
  let k := base q + l in
  if k <? 233322 then Tap k 32 None 846 (Z.to_nat (k-231966))
  else Tap k 32 None 847 (Z.to_nat (k-233322)).
Definition address q l := start q + 130 + l * 32.
Definition update q l := Tap 329274 7152 (Some (address q l)) 804 364.
Definition target q l := Some (RV.Eqn (base q+l) 32 true None
  (RV.resize 32 (tap_expr 32 (update q l)))).
Definition lanes (f:Z->Z->option RV.equation) :=
  map (fun i => map (fun j => f (Z.of_nat i) (Z.of_nat j)) (seq 0 8)) (seq 0 16).
Definition actual (f:nat -> nat -> option RV.equation) q l := f (Bus.page (row q l)) (Bus.index (row q l)).
Lemma all_writes : lanes (actual (row_at cells)) = lanes target.
Proof.
  set (cached := let a:=StqPack.bank 846 in let b:=StqPack.bank 847 in
    fun p n => nth_error (if Nat.eqb p 846 then a else b) n).
  transitivity (lanes (actual cached)).
  - unfold lanes. apply map_ext. intro i. apply map_ext. intro j.
    unfold cached,actual,row. destruct (base _ + _ <? _);cbn [Bus.page Bus.index Nat.eqb];
      unfold StqPack.bank,row_at;
      match goal with |- context[nth_error cells ?p] =>
      destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];try reflexivity;
      match goal with |- context[nth_error [] ?n] => destruct n; reflexivity end end.
  - vm_compute. reflexivity.
Qed.
Lemma found_row f q l : 0<=q<16 -> 0<=l<8 ->
  nth_error (lanes f) (Z.to_nat q) = Some (map (fun j => f q (Z.of_nat j)) (seq 0 8)).
Proof.
  intros Q L. unfold lanes. rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat q) 16) ltac:(lia)). cbn [option_map Nat.add]. now rewrite Z2Nat.id by lia.
Qed.
Lemma Some_inj {A} (a b:A) : Some a = Some b -> a=b.
Proof. congruence. Qed.
Lemma checked q l : 0<=q<16 -> 0<=l<8 -> Capture.ff 32 (row q l) (update q l).
Proof.
  intros Q L.
  pose proof (found_row (actual (row_at cells)) _ _ Q L) as E.
  rewrite all_writes,(found_row target _ _ Q L) in E. apply Some_inj in E. rename E into Eq.
  apply (f_equal (fun xs => nth_error xs (Z.to_nat l))) in Eq. cbv beta in Eq.
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt (Z.to_nat l) 8) ltac:(lia)) in Eq.
  cbn [option_map Nat.add] in Eq. rewrite Z2Nat.id in Eq by lia. apply Some_inj in Eq. symmetry in Eq.
  assert (K : key (row q l) = base q + l /\ offset (row q l) = None).
  { unfold row. destruct (base _ + _ <? _);split;reflexivity. }
  unfold Capture.ff. split;[exact (proj2 K)|]. split;[lia|]. split.
  - change (proper 32 (update q l)). unfold proper,update. cbn [size key offset Bus.page Bus.index].
    split;[vm_compute;auto|]. unfold address,start. lia.
  - rewrite (proj1 K). exact Eq.
Qed.
Definition leaf st q l:=word st (base q+l) mod 2^32.
Definition next_word st q l := pick st 32 (update q l).
Theorem edge start0 env snapshots j q l :
  DutTrace.legal start0 env snapshots (S j) -> 0<=q<16 -> 0<=l<8 ->
  leaf (fst (snapshots (S j))) q l = next_word (fst (snapshots j)) q l.
Proof.
  intros L Q N. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  pose proof (Capture.capture _ _ _ H U _ _ _ (checked q l Q N)) as E.
  change (pick (fst (snapshots (S j))) 32 (row q l) = next_word (fst (snapshots j)) q l) in E.
  assert (B:0<=next_word (fst (snapshots j)) q l < 2^32).
  { exact (proj1 (good_tap d _ H 32 (update q l) ltac:(lia) (proj1 (proj2 (proj2 (checked q l Q N)))))). }
  unfold leaf. unfold row in E. destruct (base q + l <? 233322);cbn [pick key offset] in E;
    rewrite E;now apply Z.mod_small.
Qed.
Definition layout q l:=field_at q (130+32*l) l 32.
Lemma layout_ok:forallb (fun i=>forallb (fun l=>layout (Z.of_nat i) (Z.of_nat l)) (seq 0 8)) (seq 0 16)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma read st q l : 0<=q<16 -> 0<=l<8 ->
 bitSlice (item st q) (130+32*l) (130+32*l+32)=leaf st q l.
Proof.
 intros Q B. pose proof (proj1 (forallb_forall _ _) layout_ok (Z.to_nat q)
   (proj2 (in_seq 16 0 (Z.to_nat q)) ltac:(lia))) as F.
 pose proof (proj1 (forallb_forall _ _) F (Z.to_nat l)
   (proj2 (in_seq 8 0 (Z.to_nat l)) ltac:(lia))) as R.
 cbv beta in R. rewrite !Z2Nat.id in R by lia.
 exact (field_value _ _ _ _ _ 32 Q R ltac:(lia) ltac:(lia)).
Qed.
End IqWord.
