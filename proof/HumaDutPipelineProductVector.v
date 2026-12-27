From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero Pack Select.

From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.
From Huma Require Import HumaDutGprPositivePins.
Module PipelineProductVector.
Import StqFastTypeTree StqFastTypeGate GprPositivePins.
From Huma Require Import HumaDutGprLastKind.
Definition kind (isdiv:bool):=if isdiv then 17 else 16.
Definition win (isdiv:bool) r:=if isdiv then divsel r else mul r.
Definition muted (isdiv:bool) r k:=(k=?id (alu r)) || (k=?id (win (negb isdiv) r)).
Section Modes.
Variable isdiv:bool.
Definition offM d st r:=forall k,muted isdiv r k=true -> PhysicalGuard.read d st k false.
Definition low z := negb (Z.testbit z 10 || Z.testbit z 13).
Definition ok z := low z && ((upper z=?0)||(upper z=?kind isdiv)).
Lemma combine x y : ok x=true -> ok y=true -> ok (Z.lor x y)=true.
Proof.
 unfold ok,low,upper. rewrite !Z.lor_spec,Z.shiftr_lor.
 rewrite !andb_true_iff,!negb_true_iff,!orb_false_iff,!orb_true_iff,!Z.eqb_eq.
 intros [[X Y] [A|A]] [[V W] [B|B]];rewrite X,Y,V,W,A,B;destruct isdiv;vm_compute;tauto.
Qed.
Import GprLastKind.
Fixpoint winner r v :=
 match v with
 | Blank _ _=>false
 | Mask _ c g=> ((upper (c mod 2^22) =? kind isdiv) && (id (pin g)=?id (win isdiv r)))
 | Union _ a b=>winner r a || winner r b
 end.
Fixpoint verify r v :=
 match v with
 | Blank _ _=>true
 | Mask _ c g=>ok (c mod 2^22) || (disabled g || muted isdiv r (id (pin g)))
 | Union _ a b=>verify r a && verify r b
 end.
End Modes.
Lemma checked isdiv i : (i<8)%nat -> let r:=port i in let v:=bits (StqFastTypePins.port i) in
 verify isdiv r v=true /\ winner isdiv r v=true.
Proof. intro I. destruct isdiv; do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Import GprLastKind.
Section Circuit.
Variable isdiv:bool.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Variable r:GprPositivePins.row.
Hypothesis Q:atwidth q 43.
Hypothesis Op:math (code st q).
Hypothesis Koff:offM isdiv d st r.
Hypothesis W:PhysicalGuard.read d st (id (win isdiv r)) true.
Definition result v :=
 exists z, good d st 22 (op (root v)) z /\ (ok isdiv) z=true /\
 (winner isdiv r v=true -> upper z=kind isdiv).
Lemma masked l c g :
 (ok isdiv) (c mod 2^22) || (disabled g || muted isdiv r (id (pin g)))=true ->
 control (row_at cells) q g ->
 drives l 22 (band (RV.lit 22 c) (spread (op (pin g)))) -> result (Mask l c g).
Proof.
 intros R T D. destruct (GprLastKind.control_math d st H q Q _ T) as (b & A & F).
  assert (E:ev d st (spread (op (pin g))) = value 22 (if b then Z.ones 22 else 0)).
  { unfold ev,spread,op,node,join,RV.cast. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in A. rewrite A. destruct b;reflexivity. }
  exists (if b then c mod 2^22 else 0). split.
  - split;[destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    apply (compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|destruct b;[apply Z.mod_pos_bound;lia|lia]|].
    unfold ev,band. cbn [evalExpr]. unfold ev in E. rewrite E.
    destruct b.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) (Z.ones 22))=value 22 (c mod 2^22)).
      rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity.
    + change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
  - split.
    + apply orb_true_iff in R as [V|V].
      * destruct b;[exact V|reflexivity].
      * apply orb_true_iff in V as [V|V];[rewrite (F Op V);reflexivity|].
        pose proof (Koff _ V) as K. unfold PhysicalGuard.read in A,K. rewrite K in A.
        destruct b;[discriminate|reflexivity].
    + cbn [winner]. rewrite andb_true_iff,!Z.eqb_eq. intros [U X].
      unfold PhysicalGuard.read in A,W. rewrite X,W in A. destruct b;[exact U|discriminate].
Qed.
Lemma vector v : tree (row_at cells) q v -> verify isdiv r v=true -> result v.
Proof.
 induction v as [l c|l c g|l a A b D];cbn [tree root].
 - intros T _. exists 0. split;[|split;[reflexivity|discriminate]]. split;[lia|].
   apply (compute _ _ H _ _ _ _ _ _ T).
   apply Pack.resize_same;[lia|lia|]. unfold ev,band. cbn [evalExpr].
   change (value 22 (Z.land (c mod 2^22 mod 2^22) 0)=value 22 0). now rewrite Z.land_0_r.
 - intros (_ & _ & T & X) R. exact (masked _ _ _ R T X).
 - intros [X [Y T]] N. apply andb_true_iff in N as [E L]. destruct (A X E) as (x & [P U] & X0 & F). destruct (D Y L) as (y & [R V] & Y0 & J).
    exists (Z.lor x y mod 2^22). split.
    + split;[apply Z.mod_pos_bound;lia|].
      apply (compute _ _ H _ _ _ _ _ _ T).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in U,V. rewrite U,V.
      change (value 22 (Z.land (Z.lor (x mod 2^22 mod 2^22) (y mod 2^22 mod 2^22) mod 2^22 mod 2^22) (Z.ones 22))=
        value 22 (Z.lor x y mod 2^22)).
      now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ P),(Z.mod_small _ _ R) by lia.
    + rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,
        (Z.mod_small x _ P),(Z.mod_small y _ R) by lia.
      split;[exact (combine isdiv _ _ X0 Y0)|].
      cbn [winner]. rewrite orb_true_iff. unfold ok in X0,Y0.
      rewrite andb_true_iff,orb_true_iff,!Z.eqb_eq in X0,Y0.
      unfold upper in *. rewrite Z.shiftr_lor.
      intros [Z|Z];[destruct Y0 as [_ [T0|T0]];rewrite (F Z),T0|destruct X0 as [_ [T0|T0]];rewrite (J Z),T0];destruct isdiv;reflexivity.
Qed.
End Circuit.
End PipelineProductVector.
