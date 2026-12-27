From Huma Require Import HumaDutStore.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
From Huma Require Import HumaDutArbKill HumaDutLoadAddress HumaDutPack HumaDutSelect.
Module PipelineDrobCanon.
Import NativeStore Select.
Record pins:=Row {nc:link; active:link; bad:link; comb:link; left:link; right:link; sign:tap}.
Definition table:=[
 Row (L 90572 568 580) (L 90607 552 70) (L 90493 565 123) (L 90492 552 65) (L 90490 541 330) (L 90491 541 331) (Tap 282340 86 (Some 76) 539 857);
 Row (L 91120 568 809) (L 91156 555 68) (L 91042 566 101) (L 91041 555 65) (L 91038 541 694) (L 91039 541 695) (Tap 282322 86 (Some 76) 539 858);
 Row (L 91661 569 34) (L 91694 557 219) (L 91587 566 515) (L 91586 557 216) (L 91584 542 277) (L 91585 542 278) (Tap 282306 86 (Some 76) 539 859);
 Row (L 92190 569 233) (L 92224 560 219) (L 92115 566 930) (L 92114 560 216) (L 92112 542 636) (L 92113 542 637) (Tap 282287 86 (Some 76) 539 860);
 Row (L 92736 520 364) (L 92772 512 243) (L 92658 518 277) (L 92657 514 347) (L 92655 512 372) (L 92656 512 373) (Tap 282261 32 (Some 31) 510 1160);
 Row (L 93271 520 430) (L 93304 512 534) (L 93199 518 366) (L 93198 515 68) (L 93196 512 663) (L 93197 512 664) (Tap 282250 32 (Some 31) 510 1164);
 Row (L 94008 520 496) (L 94045 512 825) (L 93923 518 455) (L 93922 516 68) (L 93920 512 954) (L 93921 513 0) (Tap 282239 32 (Some 31) 510 1168)].
Definition row i:=nth i table (hd (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (Tap 0 0 None 0 0)) table).
Fixpoint spread (n:nat) (e:RV.expr):=match n with O=>e | S m=>let r:=spread m e in join (2^(Z.of_nat n)) (2^(Z.of_nat m)) r r end.
Definition wiring v:=
 let x:=spread 5 (tap_expr 1 (sign v)) in
 proper 1 (sign v) /\ atwidth (active v) 1 /\
 drives (left v) 1 (VExprUniOp VUniNot x) /\
 drives (right v) 1 (VExprBinOp VBinEq x (RV.lit 32 (2^32-1))) /\
 drives (comb v) 1 (VExprBinOp VBinLOr (op (left v)) (op (right v))) /\
 drives (bad v) 1 (VExprUniOp VUniNot (op (comb v))) /\
 drives (nc v) 1 (la (op (active v)) (op (bad v))).
Lemma wires:Forall wiring table.
Proof. do 7 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma duplicated d st w e x:observed d st -> 0<w<2^32 -> good d st w e x ->
 good d st (w+w) (join (w+w) w e e) (parts x x w w).
Proof. intros H W X. exact (LoadAddress.combine d st w w _ _ _ _ ltac:(lia) W X X). Qed.
Lemma canonical d st i:observed d st -> (i<7)%nat -> flag st (id (nc (row i)))=false.
Proof.
 intros H I. set (v:=row i). assert (W:wiring v) by (apply (proj1 (Forall_forall _ _) wires);apply nth_In;exact I).
 destruct W as (T&A&B&C&D&E&F).
 pose proof (good_tap _ _ H 1 _ ltac:(lia) T) as G.
 pose proof (duplicated _ _ 1 _ _ H ltac:(lia) G) as G0.
 pose proof (duplicated _ _ 2 _ _ H ltac:(lia) G0) as G1.
 pose proof (duplicated _ _ 4 _ _ H ltac:(lia) G1) as G2.
 pose proof (duplicated _ _ 8 _ _ H ltac:(lia) G2) as G3.
 pose proof (duplicated _ _ 16 _ _ H ltac:(lia) G3) as G4.
 set (expr:=spread 5 (tap_expr 1 (sign v))) in B,C.
 match type of G4 with good _ _ _ _ ?y => change (good d st 32 expr y) in G4 end.
 assert (A0:PhysicalGuard.read d st (id (comb v)) true).
 { pose proof (proj1 G) as X. change (0<=pick st 1 (sign v)<2) in X.
   assert (U:pick st 1 (sign v)=0 \/ pick st 1 (sign v)=1) by lia.
   destruct U as [U|U];rewrite U in G4;pose proof (proj2 G4) as J.
   - refine (CsrIrq.lor _ _ H _ _ _ _ _ true false D _ _);
     [apply (compute _ _ H _ _ _ _ _ _ B)|apply (compute _ _ H _ _ _ _ _ _ C)];
     unfold ev,RV.resize,RV.cast;cbn [evalExpr];unfold ev in J;rewrite J;reflexivity.
   - refine (CsrIrq.lor _ _ H _ _ _ _ _ false true D _ _);
     [apply (compute _ _ H _ _ _ _ _ _ B)|apply (compute _ _ H _ _ _ _ _ _ C)];
     unfold ev,RV.resize,RV.cast;cbn [evalExpr];unfold ev in J;rewrite J;reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ F (tap_bit _ _ H _ _ _ A) (ArbKill.invert _ _ H _ _ _ _ _ E A0))).
 now rewrite andb_false_r.
Qed.
End PipelineDrobCanon.
