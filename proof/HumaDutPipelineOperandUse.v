From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutNoWrite.
From Huma Require Import HumaDutGprPositiveLookup.
From Huma Require Import HumaDutPipelineOperandDecode.
Module PipelineOperandUse.
Import PipelineOperandDecode.
Definition simple b o f := existsb (fun e=>match NoWrite.kind e with
 | NoWrite.Code=>selector b o f 0 e | _=>false end) rows.
Lemma plain b o f g : simple b o f=true -> hit b o f g=true.
Proof.
 unfold simple,hit. rewrite !existsb_exists. intros (e&I&T). exists e. split;[exact I|].
 unfold selector in *. destruct (NoWrite.kind e);try discriminate;exact T.
Qed.
Definition check (f:Z) (b:bool):=
 hit b 51 f 0 && hit b 51 f 1 &&
 (negb ((f=?0)||(f=?5)) || hit b 51 f 32) &&
 ((f=?2)||(f=?3)||simple b 99 f) &&
 ((3<=?f)||simple b 35 f) &&
 (b || (((f=?1)||(f=?5)||simple false 19 f) && hit false 19 f 0 &&
   (negb (f=?5)||hit false 19 f 32) &&
   (negb (f=?0)||simple false 103 f) &&
   ((f=?3)||(6<=?f)||simple false 3 f))).
Lemma cert: forallb (fun i=>check (Z.of_nat i) false && check (Z.of_nat i) true) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checked x b: check (bitSlice x 12 15) b=true.
Proof.
 assert (B:0<=bitSlice x 12 15<8) by exact (bitSlice_bounds 12 15 x).
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat (bitSlice x 12 15)) ltac:(apply in_seq;lia)) as K.
 cbn beta in K. rewrite Z2Nat.id in K by lia. apply andb_prop in K. destruct b;tauto.
Qed.
Lemma register x b : GprPositiveLookup.encoding x -> x mod 128=51 -> uses x b.
Proof.
 pose proof (checked x b) as K. unfold check in K. rewrite !andb_true_iff in K.
 destruct K as [[[[[A B] C] _] _] _].
 unfold uses,GprPositiveLookup.encoding,GprPositiveLookup.legal. intros E O. rewrite O in E |- *.
 destruct E as [E|[E|[[_ [Y|[Y|[Y D]]]]|[E _]]]];try discriminate;rewrite Y;[exact A|exact B|].
 destruct D as [D|D];rewrite D in C |- *;exact C.
Qed.
Lemma immediate x : GprPositiveLookup.encoding x -> x mod 128=19 -> uses x false.
Proof.
 pose proof (checked x false) as K. unfold check in K. apply andb_prop in K as [_ K]. rewrite orb_false_l in K.
 rewrite !andb_true_iff in K. destruct K as [[[[A B] C] _] _].
 unfold uses,GprPositiveLookup.encoding,GprPositiveLookup.legal. intros E O. rewrite O in E |- *.
 destruct E as [E|[E|[[E _]|[_ [[U V]|[Y|[Y D]]]]]]];try discriminate.
 - apply plain. rewrite !orb_true_iff,!Z.eqb_eq in A. tauto.
 - now rewrite Y.
 - now rewrite Y,D;rewrite D in C.
Qed.
Lemma branch x b : x mod 128=99 -> bitSlice x 12 15<>2 -> bitSlice x 12 15<>3 -> uses x b.
Proof.
 intros O X Y. pose proof (checked x b) as K. unfold check in K. rewrite !andb_true_iff in K.
 destruct K as [[[_ F] _] _]. unfold uses. rewrite O. apply plain. rewrite !orb_true_iff,!Z.eqb_eq in F. tauto.
Qed.
Lemma store x b : x mod 128=35 -> bitSlice x 12 15<3 -> uses x b.
Proof.
 intros O X. pose proof (checked x b) as K. unfold check in K. rewrite !andb_true_iff in K.
 destruct K as [[_ F] _]. unfold uses. rewrite O. apply plain. rewrite orb_true_iff,Z.leb_le in F. destruct F;[lia|assumption].
Qed.
Lemma jump x : x mod 128=103 -> bitSlice x 12 15=0 -> uses x false.
Proof.
 intros O X. pose proof (checked x false) as K. unfold check in K. apply andb_prop in K as [_ K]. rewrite orb_false_l in K.
 apply andb_prop in K as [K _]. apply andb_prop in K as [_ F]. unfold uses. rewrite O,X. apply plain. rewrite X in F. exact F.
Qed.
Lemma load x : x mod 128=3 -> bitSlice x 12 15<>3 -> bitSlice x 12 15<6 -> uses x false.
Proof.
 intros O X Y. pose proof (checked x false) as K. unfold check in K. apply andb_prop in K as [_ K]. rewrite orb_false_l in K.
 apply andb_prop in K as [_ F]. unfold uses. rewrite O. apply plain.
 rewrite !orb_true_iff,Z.leb_le,Z.eqb_eq in F. destruct F as [[D|D]|D];[contradiction|lia|exact D].
Qed.
End PipelineOperandUse.
