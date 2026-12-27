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

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBDSelect.
From Huma Require Import HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite.
Module StqFastTypeQBDPort.
Import StqFastTypeQBDSelect MatchFtqBus StqFastTypeQBDExclusive.
Definition neg l:=nth l [(ReadZero.L 31509 520 117);(ReadZero.L 31516 532 929);(ReadZero.L 31522 565 50);(ReadZero.L 31529 579 912)] (L 0 0 0).
Definition circuit a b c :=
 located (ReadZero.page a) (idx a) (id a) 16 /\
 row_at cells (ReadZero.page b) (idx b) = Some (assignment (id b) 16 (VExprUniOp VUniNeg (RV.resize 16 (node (id a))))) /\
 row_at cells (ReadZero.page c) (idx c) = Some (assignment (id c) 16 (VExprBinOp VBinAdd (node (id b)) (RV.lit 16 1))).
Lemma cert l : (l<4)%nat -> circuit (free l) (neg l) (mask l).
Proof. intro I. do 4 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Lemma data d st l : observed d st -> (l<4)%nat ->
 let x:=word st (id (free l)) in
 word st (id (mask l))= ((-x) mod 2^16).
Proof.
 intros H I x. destruct (cert l I) as (F&A&B).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. fold x in W,V.
 assert (N:rd d st (id (neg l))=value 16 (2^16-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 16 (RV.resize 16 (node (id (free l)))) x
     (conj W (Pack.resize_same d st 16 (node (id (free l))) x ltac:(lia) W V)))). }
 assert (Y:good d st 16 (node (id (mask l))) ((-x) mod 2^16)).
 { assert (R:0<=(-x) mod 2^16<2^16) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 16 (Z.land ((((2^16-1-x) mod 2^16+1) mod 2^16) mod 2^16) (Z.ones 16))=value 16 ((-x) mod 2^16)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^16-1-x) (2^16)) by lia.
   replace (2^16-1-x+1) with (-x+1*2^16) by lia. rewrite Z.mod_add by lia. reflexivity. }
 exact (same _ _ _ _ _ Y).
Qed.
Lemma selected_bit d st l i : observed d st -> (l<4)%nat -> (i<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) l ->
 let x:=word st (id (free l)) in
 Z.testbit x (Z.of_nat i)=true /\ Z.testbit (-x) (Z.of_nat i)=true.
Proof.
 intros H L0 I A x.
 pose proof (StqFastTypeQBDSelect.selected st (put i) _ l ltac:(apply Nat2Z.is_nonneg) (write_masks _ I) A) as M.
 change (Z.testbit (word st (id (pin l))) (Z.of_nat i)=true) in M.
 rewrite (same _ _ _ _ _ (sent _ _ H _ L0)),!Z.land_spec in M.
 unfold val in M. rewrite (data _ _ _ H L0),Z.mod_pow2_bits_low in M by lia.
 apply andb_true_iff in M as [M _]. exact (proj1 (andb_true_iff _ _) M).
Qed.
Lemma at_most d st l i j : observed d st -> (l<4)%nat -> (i<j<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) l ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports j) l -> False.
Proof.
 intros H L I A B. pose proof (selected_bit _ _ _ i H L ltac:(lia) A) as M.
 pose proof (selected_bit _ _ _ j H L ltac:(lia) B) as N.
 pose proof (PtwOneHot.least _ (Z.of_nat i) (Z.of_nat j) ltac:(lia) (proj1 N) (proj2 N)) as E.
 cbv zeta in M. rewrite E in M. discriminate (proj1 M).
Qed.
Theorem unique d st l i j : observed d st -> (l<4)%nat -> (i<16)%nat -> (j<16)%nat ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports i) l ->
 StqFastTypeQBStdTree.route st (StqFastTypeQBStdWrite.ports j) l -> i=j.
Proof.
 intros H L I J A B. destruct (Nat.lt_trichotomy i j) as [K|[K|K]];[|exact K|];
 exfalso;[exact (at_most _ _ _ i j H L ltac:(lia) A B)|exact (at_most _ _ _ j i H L ltac:(lia) B A)].
Qed.
End StqFastTypeQBDPort.
