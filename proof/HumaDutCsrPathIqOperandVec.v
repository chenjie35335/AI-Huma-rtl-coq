From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutGprPermitEval.
From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
Module CsrPathIqOperandVec.
Import GprPositivePins GprPositiveBit GprPositiveOp.
Section Vector.
Variable z:Z.
Hypothesis Zb:9<=z<=15.
Fixpoint enabled v j :=
 match v with
 | Mask _ c g => Z.testbit c z && (id (pin g) =? j)
 | Union _ a b => enabled a j || enabled b j
 | _=>false end.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma set q v j : tree (row_at cells) q v -> enabled v j=true -> B j true ->
    Z.testbit (word st (id (root v))) z=true.
Proof.
  induction v as [l c|l c g|l a A b D];cbn [enabled tree root].
  - discriminate.
  - intros [_ [_ T]] M R. rewrite andb_true_iff,Z.eqb_eq in M. destruct M as [F <-].
    assert (E:ev d st (spread (op (pin g))) = value 22 (Z.ones 22)).
    { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
      unfold PhysicalGuard.read in R. now rewrite R. }
    assert (G:good d st 22 (op l) (c mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      apply Pack.resize_same;[lia|apply Z.mod_pos_bound;lia|].
      unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
      change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low by lia. exact F.
  - intros [X [Y T]] M J.
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ X)) as [P U].
    destruct (PhysicalPc.get d st H _ _ _ _ (width _ _ Y)) as [R V].
    set (x:=word st (id (root a))) in *. set (y:=word st (id (root b))) in *.
    assert (G:good d st 22 (op l) (Z.lor x y mod 2^22)).
    { split;[apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia. }
    rewrite (MatchFtqBus.same _ _ _ _ _ G),Z.mod_pow2_bits_low,Z.lor_spec by lia.
    apply orb_true_iff. apply orb_true_iff in M as [M|M];[left;exact (A X M J)|right;exact (D Y M J)].
Qed.
End Circuit.
End Vector.
Lemma marked i z : (i<8)%nat -> 14<=z<=15 ->
 let v:=bits (GprPermitPins.port i) in let r:=GprPositivePins.port i in
 enabled z v (id (alu r))=true /\ enabled z v (id (mul r))=true /\ enabled z v (id (divsel r))=true.
Proof. intros I Zb. assert (z=14 \/ z=15) by lia. destruct H as [->| ->];do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma request i z : (i<8)%nat -> 14<=z<=15 ->
 let x:=GprPermitPins.port i in code st (queue x)=51 ->
 Z.testbit (word st (id (root (bits x)))) z=true.
Proof.
 intros I Zb x K.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_).
 destruct (marked _ _ I Zb) as (F&G&J).
 set (r:=GprPositivePins.port i) in *.
 pose proof (proj1 (GprPositivePins.wires _ I)) as T. unfold route in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[[[[[[[[[[_ R] O] E] N] A] M] U] D] _] _] _]. fold x in Q,Tree. fold x r in R,O,E,N,A,M,U,D.
  pose proof (opcode _ _ H _ Q _ _ R ltac:(lia)) as X. rewrite K in X.
  change (PhysicalGuard.read d st (id (regsel r)) true) in X.
  pose proof (piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  pose proof (different _ _ H _ _ _ O V) as C.
  pose proof (cmp _ _ H _ _ _ _ E V ltac:(lia)) as Y.
  destruct (_ =? 1) eqn:K7.
  - pose proof (pair_ok _ _ H _ _ _ _ _ M X Y) as P.
    destruct (piece_value _ _ H _ Q 25 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Z L].
    destruct (bool1 _ Z) as [b B]. rewrite B in L.
    destruct b.
    + refine (set z ltac:(lia) d st H _ _ _ Tree J _).
      exact (TrapLogic.band d st H _ _ _ _ _ true true (GprPositiveMask.extract _ _ _ _ D) P L).
    + refine (set z ltac:(lia) d st H _ _ _ Tree G _). exact (pair_ok _ _ H _ _ _ _ _ U P (inv _ _ H _ _ false N L)).
  - refine (set z ltac:(lia) d st H _ _ _ Tree F _). exact (pair_ok _ _ H _ _ _ _ _ A X C).
Qed.
End Circuit.
End CsrPathIqOperandVec.
