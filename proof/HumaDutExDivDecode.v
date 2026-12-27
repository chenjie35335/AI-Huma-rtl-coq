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
(* idu_ctrl_decode.sv:222-225 and 263. RV64 is false on this generated
   design. The four terms of raw_is_word all collapse to literal zeros. *)
Module ExDivDecode.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma raw_is_word : B 152380 false.
Proof.
 assert (A:B 152370 false).
 { apply (compute _ _ H 152370 1 0 465 (VExprBinOp VBinBOr (RV.lit 1 0) (RV.lit 1 0)) _
     ltac:(vm_compute;reflexivity)). reflexivity. }
 assert (C:B 152372 false).
 { apply (compute _ _ H 152372 1 13 1016 (VExprBinOp VBinBOr (node 152370) (RV.lit 1 0)) _
     ltac:(vm_compute;reflexivity)). unfold ev,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A;reflexivity. }
 apply (compute _ _ H 152380 1 57 150 (VExprBinOp VBinBOr (node 152372) (RV.lit 1 0)) _
     ltac:(vm_compute;reflexivity)). unfold ev,node,RV.resize,RV.cast.
 cbn [evalExpr]. unfold PhysicalGuard.read in C. rewrite C;reflexivity.
Qed.
Definition outputs8 := [135144;137644;140130;142650;145169;147723;150249;152747].
Theorem decoded : Forall (fun k=>flag st k=false) outputs8.
Proof.
 unfold outputs8.
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 135144 400 98 152380 135094 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 135094 394 77 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 137644 401 28 152380 137619 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 137619 394 139 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 140130 401 68 152380 140118 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 140118 394 201 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 142650 401 108 152380 142601 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 142601 394 263 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 145169 401 148 152380 145134 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 145134 394 325 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 147723 401 188 152380 147660 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 147660 394 387 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 150249 401 228 152380 150224 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 150224 394 449 ltac:(vm_compute;auto)))|].
 constructor; [apply (ReadRoute.bit_value d st);exact (gate_and _ _ H 152747 401 268 152380 152710 false _
   ltac:(vm_compute;reflexivity) raw_is_word (tap_bit _ _ H 152710 394 511 ltac:(vm_compute;auto)))|].
 constructor.
Qed.
End Circuit.
End ExDivDecode.
