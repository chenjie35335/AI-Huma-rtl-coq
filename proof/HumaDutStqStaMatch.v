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
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMux HumaDutStqDataMatch HumaDutStqStaRows.
Import StqDataRows StqDataMatch StqStaRows.
Module StqStaMatch.
Definition cache :=
  let b8 := bank 8 in
  let b11 := bank 11 in
  let b12 := bank 12 in
  let b297 := bank 297 in
  let b301 := bank 301 in
  let b302 := bank 302 in
  let b305 := bank 305 in
  let b856 := bank 856 in
  let b857 := bank 857 in
  fun p n => nth_error (
    if Z.of_nat p =? 8 then b8 else
    if Z.of_nat p =? 11 then b11 else
    if Z.of_nat p =? 12 then b12 else
    if Z.of_nat p =? 297 then b297 else
    if Z.of_nat p =? 301 then b301 else
    if Z.of_nat p =? 302 then b302 else
    if Z.of_nat p =? 305 then b305 else
    if Z.of_nat p =? 856 then b856 else
    if Z.of_nat p =? 857 then b857 else
    bank p) n.
Lemma cached p n : cache p n = row_at cells p n.
Proof.
  unfold cache. enough (forall p, nth_error (bank p) n = row_at cells p n) as T.
  { repeat match goal with
    | |- context[if Z.of_nat p =? ?k then _ else _] =>
      destruct (Z.of_nat p =? k) eqn:?; [replace p with (Z.to_nat k) by
        (match goal with E : (Z.of_nat p =? k) = true |- _ => apply Z.eqb_eq in E;lia end);apply T|]
    end. apply T. }
  clear p. intro p. unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
    try reflexivity;destruct n;reflexivity.
Qed.
Definition cell p n := Pin (match cache p n with Some r => RV.lhs r | None => 0 end) p n.
Definition cmp n := if n <? 1294 then cell 11 (Z.to_nat n) else cell 12 (Z.to_nat (n-1294)).
Definition locate i q := Circuit
  (cell 8 (Z.to_nat (209+i*68+q))) (cmp (249+i+23*q)) (cmp (255+i+23*q))
  (cell 297 (Z.to_nat (202+i*67+q)))
  (if i =? 0 then if q <? 17 then cell 301 (Z.to_nat (545+q)) else cell 302 (Z.to_nat (q-17))
   else cell 302 (Z.to_nat ((if i =? 1 then 56 else 129)+q))).
Definition paths := Eval vm_compute in
  map (fun i => map (fun q => locate i (Z.of_nat q)) (seq 0 64)) [0;1;2].
Definition net i q := nth (Z.to_nat q) (nth i paths []) (locate 0 0).
Definition tested i s h ns :=
  fold_right (fun n P => let q:=Z.of_nat n in StqDataMatch.verified cache q s (h (gates q)) (net i q) /\ P) True ns.
Lemma from_list i s h q : tested i s h (seq 0 64) -> 0 <= q < 64 ->
  StqDataMatch.verified (row_at cells) q s (h (gates q)) (net i q).
Proof.
  intros K Q. apply (StqDataMatch.ext _ _ _ _ _ _ cached).
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  revert N K. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End StqStaMatch.
