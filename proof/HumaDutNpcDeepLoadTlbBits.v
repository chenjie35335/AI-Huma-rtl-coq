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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutReclaim.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDPaths HumaDutPtwNextDSolve.
Import ArbBus PtwDrobCheck PtwDPaths.

From Huma Require Import HumaDutNpcDeepStaTlbChain HumaDutNpcDeepStaTlbThreshold.
Import NpcDeepStaTlbChain NpcDeepStaTlbThreshold.

Module NpcDeepLoadTlbBits.
Record column:=B {select_:link; inner:link; links:list routewire}.
Definition root c:=outer (inner c) (links c).
Definition upper p n:=t (pageReg p) (regwidth p) (offset_ p+Z.of_nat n-12).
Definition lower p n:=t (va p) 86 (Z.of_nat n+45).
Definition alternate p n:=if Nat.ltb n 12 then Zero 1 else Wire 1 (upper p n).
Definition sel p n c:=VExprCond (op (select_ c)) (tap_expr 1 (lower p n)) (expr (alternate p n)).
Definition less p n x:=
 match x with
 | VExprBinOp VBinBAnd (VExprCast w (VExprBinOp VBinLt
    (VExprSystemTfCall VSystemTfSigned [a]) (VExprSystemTfCall VSystemTfSigned [b]))) c =>
   same w (RV.num 1) && same a (RV.num (Z.of_nat n)) && same b (op (amount p)) && same c (RV.lit 1 1)
 | _ => false end.
Lemma less_ok p n x:less p n x=true -> x=RV.resize 1 (threshold p n).
Proof.
 unfold less. repeat match goal with |- context[match ?a with _=>_ end] => destruct a;try discriminate end.
 rewrite !andb_true_iff. intros [[[A B0] C] D].
 rewrite (same_ok _ _ A),(same_ok _ _ B0),(same_ok _ _ C),(same_ok _ _ D). reflexivity.
Qed.
Definition pinb (f:lookup_fn) p n l:=
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k w false None e)=>(k=?id l) && (w=?1) && less p n e
 | _=>false end.
Lemma pin_ok p n l:pinb cell p n l=true -> drives l 1 (threshold p n).
Proof.
 unfold pinb,cell,drives. destruct (row_at cells _ _) as [[k w [|] [t|] e]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] D]. rewrite (less_ok _ _ _ D). reflexivity.
Qed.
Definition verify f g p cs n c:=
 pinb f p n (select_ c) && tapb f (lower p n) 1 && validb f (alternate p n) &&
 lineb f (inner c) 1 false (sel p n c) && check f g 1 (inner c) cs (links c).
Lemma restore ps qs p cs n c:
 verify (cache cells ps) (cache inputs qs) p cs n c=verify cell ext p cs n c.
Proof.
 unfold verify. rewrite (PtwDSolve.tap_eq ps),(PtwDSolve.bus_eq ps),NpcDeepStaTlbChain.restore.
 unfold pinb,lineb,cell;now rewrite !cache_ok.
Qed.
From Huma Require Import HumaDutMatchDiagTrace.
Definition virtual st p:=pick st 32 (t (va p) 86 45).
Definition src st p n:=if use_va st p n then Z.testbit (virtual st p) (Z.of_nat n)
 else Z.testbit (word st (id (pageReg p))) (offset_ p+Z.of_nat n-12).
Lemma column_ok d st p cs n c:
 observed d st -> routed d st -> valid p -> (n<22)%nat ->
 verify cell ext p cs n c=true -> agree st cs ->
 flag st (id (root c))=src st p n.
Proof.
 intros H U V N. unfold verify. rewrite !andb_true_iff. intros [[[[A B0] C] D] E] Q.
 apply pin_ok in A. apply line_ok in D. apply tap_ok in B0. apply valid_ok in C.
 pose proof (ArbBus.evaluate _ _ _ H C) as Y.
 assert (W:width (alternate p n)=1) by (unfold alternate;destruct (Nat.ltb _ _);reflexivity). rewrite W in Y.
 unfold flag,root. rewrite (NpcDeepStaTlbChain.read _ _ 1 _ _ _ H U ltac:(lia) (width_of _ _ _ D) E Q),
   (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D (choose _ _ _ _ _ H V N A)
      (Bus.good_tap _ _ H 1 _ ltac:(lia) B0) Y).
 unfold src. destruct (use_va st p n) eqn:X.
 - change ((bitSlice (word st (id (va p))) (Z.of_nat n+45) (Z.of_nat n+45+1)=?1)=Z.testbit (virtual st p) (Z.of_nat n)).
   rewrite Reclaim.extract by lia.
   change (Z.testbit (word st (id (va p))) (Z.of_nat n+45)=Z.testbit (bitSlice (word st (id (va p))) 45 (45+32)) (Z.of_nat n)).
   rewrite MatchDiagTrace.slice_bits by lia.
   rewrite (proj2 (Z.ltb_ge (Z.of_nat n) 0) ltac:(lia)),(proj2 (Z.leb_gt 32 (Z.of_nat n)) ltac:(lia));reflexivity.
 - unfold use_va in X. unfold alternate. rewrite (proj1 (proj1 (orb_false_iff _ _) X)).
   change ((bitSlice (word st (id (pageReg p))) (offset_ p+Z.of_nat n-12) (offset_ p+Z.of_nat n-12+1)=?1)=Z.testbit (word st (id (pageReg p))) (offset_ p+Z.of_nat n-12)).
   apply Reclaim.extract. unfold alternate in C. rewrite (proj1 (proj1 (orb_false_iff _ _) X)) in C.
   exact (proj1 (proj2 (proj2 C))).
Qed.
End NpcDeepLoadTlbBits.

