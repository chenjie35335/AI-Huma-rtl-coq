From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutPtwNextOneHot HumaDutMatchFtqLogic.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeQBWidthSelect.
Module StqFastTypeQBWidthOneHot.
Import StqFastTypeQBWidthSelect MatchFtqBus.
Definition circuit a b c o :=
 located (ReadZero.page a) (idx a) (id a) 64 /\
 row_at cells (ReadZero.page b) (idx b) = Some (assignment (id b) 64 (VExprUniOp VUniNeg (RV.resize 64 (node (id a))))) /\
 row_at cells (ReadZero.page c) (idx c) = Some (assignment (id c) 64 (VExprBinOp VBinAdd (node (id b)) (RV.lit 64 1))) /\
 row_at cells (ReadZero.page o) (idx o) = Some (assignment (id o) 64 (VExprBinOp VBinBAnd (node (id a)) (node (id c)))).
Definition source l:=nth l [(ReadZero.L 26930 123 893);(ReadZero.L 26946 160 80);(ReadZero.L 26965 193 31)] (ReadZero.L 0 0 0).
Definition neg l:=nth l [(ReadZero.L 26931 129 343);(ReadZero.L 26947 161 128);(ReadZero.L 26966 195 28)] (ReadZero.L 0 0 0).
Definition inc l:=nth l [(ReadZero.L 26932 130 769);(ReadZero.L 26949 162 77);(ReadZero.L 26967 196 395)] (ReadZero.L 0 0 0).
Lemma cert l : (l<3)%nat -> circuit (source l) (neg l) (inc l) (issue l).
Proof. intro I. do 3 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<3)%nat ->
 let x:=word st (id (source l)) in
 word st (id (issue l))=Z.land x ((-x) mod 2^64).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B&C).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (node (id (source l)))) x
     (conj W (Pack.resize_same d st 64 (node (id (source l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node (id (inc l))) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
    (clear_bits _ _ 64 ltac:(lia) (node (id (source l))) _ _ _ (conj W V) Y))).
Qed.

Lemma at_most d st l i j : observed d st -> (l<3)%nat -> (i<j<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) j -> False.
Proof.
 intros H L I A B. pose proof (read_masks _ L) as C.
 pose proof (StqFastTypeQBWidthSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg) C A) as M.
 pose proof (StqFastTypeQBWidthSelect.selected st (sel l) _ j ltac:(apply Nat2Z.is_nonneg) C B) as N.
 unfold sel in M,N. cbn [fst snd] in M,N.
 rewrite (data _ _ _ H L),Z.land_spec,Z.mod_pow2_bits_low,andb_true_iff in M,N by lia.
 pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) (proj1 N) (proj2 N)) as E.
 rewrite E in M. discriminate (proj1 M).
Qed.
Theorem unique d st l i j : observed d st -> (l<3)%nat -> (i<64)%nat -> (j<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) j -> i=j.
Proof.
 intros H L I J A B. destruct (Nat.lt_trichotomy i j) as [K|[K|K]];[|exact K|];
 exfalso;[exact (at_most _ _ _ i j H L ltac:(lia) A B)|exact (at_most _ _ _ j i H L ltac:(lia) B A)].
Qed.
End StqFastTypeQBWidthOneHot.
