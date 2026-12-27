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
Module StqDataRows.
(* The three execution ports in increasing priority order. *)
Record source := Src { valid_id:pin; slot_id:pin; rob_id:pin; phase_id:pin; operand_id:pin }.
Definition src0 := Src (Pin 53081 296 110) (Pin 236527 849 555) (Pin 236520 849 548)
  (Pin 236519 849 547) (Pin 324600 108 77).
Definition src1 := Src (Pin 53102 296 111) (Pin 236556 849 584) (Pin 236549 849 577)
  (Pin 236548 849 576) (Pin 324581 108 78).
Definition src2 := Src (Pin 53123 296 112) (Pin 236614 849 642) (Pin 236607 849 635)
  (Pin 236606 849 634) (Pin 324557 108 79).
Definition src_ok s :=
  at_pin (valid_id s) 1 /\ at_pin (slot_id s) 6 /\ at_pin (rob_id s) 7 /\
  at_pin (phase_id s) 1 /\ at_pin (operand_id s) 32.
Lemma sources : src_ok src0 /\ src_ok src1 /\ src_ok src2.
Proof. vm_compute. repeat constructor. Qed.
Definition packet s :=
  join 47 46 (ref (valid_id s)) (join 46 33
    (join 13 7 (ref (slot_id s)) (ref (rob_id s)))
    (join 33 32 (ref (phase_id s)) (ref (operand_id s)))).
Record stages := Stages { hit0:pin; hit1:pin; hit2:pin; payload0:pin; payload1:pin }.
Definition fast :=
  let a := bank 305 in let b := bank 306 in
  fun p n => if Z.of_nat p =? 305 then nth_error a n
    else if Z.of_nat p =? 306 then nth_error b n else cache p n.
Lemma fast_eq p n : fast p n = row_at cells p n.
Proof.
  unfold fast. destruct (Z.of_nat p =? 305) eqn:X;[apply Z.eqb_eq in X;replace p with 305%nat by lia|].
  - unfold bank,row_at. generalize (nth_error cells 305). intros [s|];[destruct (RV.decode s)|];try reflexivity;destruct n; reflexivity.
  - destruct (Z.of_nat p =? 306) eqn:Y;[apply Z.eqb_eq in Y;replace p with 306%nat by lia|apply cached].
    unfold bank,row_at. generalize (nth_error cells 306). intros [s|];[destruct (RV.decode s)|];try reflexivity;destruct n; reflexivity.
Qed.
Definition grab_pin p n := Pin (match fast p n with Some x => RV.lhs x | None => 0 end) p n.
Definition discover n := Stages (grab_pin 305 (482+n)) (grab_pin 306 (60+n)) (grab_pin 306 (133+n))
  (grab_pin 308 (213+n)) (grab_pin 313 (446+n)).
Definition stages_list := Eval vm_compute in map discover (seq 0 64).
Definition path q := nth (Z.to_nat q) stages_list (discover 0).
Definition seen t := VExprUniOp VUniOr
  (join 3 2 (ref (hit2 t)) (join 2 1 (ref (hit1 t)) (ref (hit0 t)))).
Definition verified f q :=
  let t := path q in let u := port_at q in
  member f (hit0 t) 1 /\ member f (hit1 t) 1 /\ member f (hit2 t) 1 /\
  route_eq f (std u) 1 (seen t) /\
  route_eq f (payload0 t) 47 (VExprCond (ref (hit0 t)) (packet src0) (RV.lit 47 0)) /\
  route_eq f (payload1 t) 47 (VExprCond (ref (hit1 t)) (packet src1) (ref (payload0 t))) /\
  route_eq f (std_payload u) 47 (VExprCond (ref (hit2 t)) (packet src2) (ref (payload1 t))).
Definition tested ns := fold_right (fun n P => verified fast (Z.of_nat n) /\ P) True ns.
Lemma checked : tested (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
Lemma ext (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof. intros E C. unfold verified,member,route_eq in *. repeat rewrite E in C. exact C. Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q. apply (ext _ _ _ fast_eq).
  assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
  pose proof checked as K. revert N K. generalize (seq 0 64).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
End StqDataRows.
