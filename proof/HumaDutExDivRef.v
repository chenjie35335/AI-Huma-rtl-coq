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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
Module ExDivRef.
Definition ref_pair st (sg:bool) :=
 if sg then (word st 62832,word st 59562) else (word st 64462,word st 61188).
Definition x st := word st 215200.
Definition y st := word st 215215.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma bx : PhysicalPc.holds d st 215200 32 (x st).
Proof. exact (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto)). Qed.
Lemma by0 : PhysicalPc.holds d st 215215 32 (y st).
Proof. exact (PhysicalPc.get _ _ H 215215 32 826 229 ltac:(vm_compute;auto)). Qed.
Lemma zero : B 59509 (y st =? 0).
Proof.
 apply (compute d st H 59509 1 826 357 (not5 (node 215215)) _ ltac:(vm_compute;reflexivity)).
 destruct by0 as [Y S]. unfold ev,not5,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in S. rewrite S.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (y st mod 2^32 =? 0)))) = value 1 (Z.b2z (y st =? 0))).
 rewrite (Z.mod_small _ _ Y). destruct (y st=?0);reflexivity.
Qed.
Lemma overflow : x st = Divider.high -> y st=Divider.radix-1 -> B 59536 true.
Proof.
 intros X Y. destruct bx as [_ L]. destruct by0 as [_ R]. rewrite X in L. rewrite Y in R.
 assert (A:B 59522 true).
 { apply (compute _ _ H 59522 1 826 310 (VExprBinOp VBinEq (node 215200) (RV.lit 32 2147483648))
     _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in L. rewrite L;reflexivity. }
 assert (C:B 59527 true).
 { apply (compute _ _ H 59527 1 826 358 (VExprBinOp VBinEq (node 215215) (RV.lit 32 4294967295))
     _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. rewrite R;reflexivity. }
 exact (gate_and _ _ H 59536 826 494 _ _ true true ltac:(vm_compute;reflexivity) A C).
Qed.
Lemma select32 k p n g a f b u v :
 row_at cells p n = Some (assignment k 32 (VExprCond (node g) a f)) ->
 B g b -> Select.good d st 32 a u -> Select.good d st 32 f v ->
 word st k = if b then u else v.
Proof.
 intros D A X Y.
 pose proof (proj2 (mux _ _ H _ _ _ 32 _ _ _ _ _ _ D ltac:(lia) A X Y)) as E.
 assert (T:located p n k 32) by (unfold located;rewrite D;split;reflexivity).
 change (rd d st k=value 32 (if b then u else v)) in E.
 rewrite (proj1 (typed _ _ H _ _ _ _ T)) in E. unfold word at 1. rewrite E;reflexivity.
Qed.
Lemma pair_mux sg :
 ref_pair st sg = if y st=?0 then (x st,4294967295)
   else if sg then (word st 62819,word st 59549) else (word st 64449,word st 61175).
Proof.
 assert (O:Select.good d st 32 (RV.lit 32 4294967295) 4294967295) by (split;[lia|reflexivity]).
 unfold ref_pair. destruct sg.
 - rewrite (select32 62832 826 743 59509 (node 215200) (node 62819) _ _ _ ltac:(vm_compute;reflexivity)
     zero bx (PhysicalPc.get _ _ H 62819 32 826 625 ltac:(vm_compute;auto))).
   rewrite (select32 59562 826 742 59509 _ (node 59549) _ _ _ ltac:(vm_compute;reflexivity)
     zero O (PhysicalPc.get _ _ H 59549 32 826 624 ltac:(vm_compute;auto))).
   destruct (y st=?0);reflexivity.
 - rewrite (select32 64462 826 496 59509 (node 215200) (node 64449) _ _ _ ltac:(vm_compute;reflexivity)
     zero bx (PhysicalPc.get _ _ H 64449 32 826 361 ltac:(vm_compute;auto))).
   rewrite (select32 61188 826 495 59509 _ (node 61175) _ _ _ ltac:(vm_compute;reflexivity)
     zero O (PhysicalPc.get _ _ H 61175 32 826 359 ltac:(vm_compute;auto))).
   destruct (y st=?0);reflexivity.
Qed.
Theorem div_zero sg : y st=0 ->
 ref_pair st sg = (x st,4294967295) /\ ref_pair st sg = Divider.compute sg (x st) (y st).
Proof.
 intros Y. rewrite pair_mux,Y,Divider.division_zero by exact (proj1 bx). split;reflexivity.
Qed.
Theorem div_overflow : x st=Divider.high -> y st=Divider.radix-1 ->
 ref_pair st true = (0,Divider.high) /\ ref_pair st true = Divider.compute true (x st) (y st).
Proof.
 intros X Y. rewrite X,Y,Divider.division_overflow. enough (E:ref_pair st true=(0,Divider.high)) by exact (conj E E).
 rewrite pair_mux,Y. pose proof (overflow X Y) as A.
 pose proof (select32 62819 826 625 59536 (RV.lit 32 0) (node 62806) true 0 _
    ltac:(vm_compute;reflexivity) A (conj (ltac:(lia):0<=0<2^32) eq_refl)
    (PhysicalPc.get _ _ H 62806 32 826 360 ltac:(vm_compute;auto))) as R.
 pose proof (select32 59549 826 624 59536 (RV.lit 32 2147483648)
    (tap_expr 32 (Tap 59495 33 (Some 0) 826 356)) true 2147483648 _
    ltac:(vm_compute;reflexivity) A (conj (ltac:(lia):0<=2147483648<2^32) eq_refl)
    (good_tap _ _ H 32 (Tap 59495 33 (Some 0) 826 356) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as D.
 rewrite R,D;reflexivity.
Qed.
End Circuit.
End ExDivRef.
