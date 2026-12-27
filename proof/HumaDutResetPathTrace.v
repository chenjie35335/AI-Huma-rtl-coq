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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutResetPaths HumaDutResetPropagate HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutResetPathMux HumaDutResetPathRows.
Module ResetPathTrace.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ResetEval ResetPropagate ResetPaths ResetPathRows.
Lemma follow start env s j m xs t : DutTrace.legal start env s (S j) ->
 DutTrace.signal (env j) reset_n_id 1 1 -> consistent m ->
 valid (fst (s j)) t -> walk m t xs=true -> valid (fst (s j)) (finish t xs).
Proof.
 intros L R C. destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
 destruct (ExDivTrace.timing _ _ _ _ L) as [f [O [U [_ X]]]].
 revert t. induction xs as [|[k [x|]] xs IH];intros t F W;[exact F| |].
 - apply andb_true_iff in W as [V W]. exact (IH _ (more _ _ k F (ResetPathMux.bypass d _ _ _ _ H C F I D R k x V)) W).
 - apply andb_true_iff in W as [V W]. exact (IH _ (more _ _ k F
   (one _ _ _ _ false _ O U C X ltac:(discriminate) t false k F V)) W).
Qed.
Lemma quiet_generic start env s j m : consistent m -> audit m=true -> DutTrace.legal start env s (S (S (S j))) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 valid (fst (s (S (S j)))) final /\ forallb (marked final) targets=true.
Proof.
 intros C W L R Run. pose proof (DutEdge.previous _ _ _ _ L) as L2.
 pose proof (DutEdge.previous _ _ _ _ L2) as L1.
 destruct (ExDivTrace.timing _ _ _ _ L1) as [d0 [H0 [U0 [_ X0]]]].
 destruct (ExDivTrace.timing _ _ _ _ L2) as [d1 [H1 [U1 [_ X1]]]].
 destruct (ExDivTrace.timing _ _ _ _ L) as [d2 [H2 [U2 [_ X2]]]].
 assert (B:true=true -> ExDivTrace.rst env j=false).
 { intros _. unfold ExDivTrace.rst,LoadLogic.flag,word. rewrite (proj2 R). reflexivity. }
 unfold audit in W.
 apply andb_true_iff in W as [W Endpoints].
 apply andb_true_iff in W as [W E].
 apply andb_true_iff in W as [W D].
 apply andb_true_iff in W as [W K].
 apply andb_true_iff in W as [A B1].
 pose proof (sweep _ _ _ _ _ _ H0 U0 C X0 B pre _ (empty _) A) as V0.
 pose proof (edge _ _ _ _ _ _ H0 U0 C X0 B bank _ V0 B1) as R1.
 pose proof (follow _ _ _ _ _ path t1 L2 Run C R1 K) as W1.
 pose proof (edge _ _ _ _ false _ H1 U1 C X1 ltac:(discriminate) bank2 ready W1 D) as R2.
 pose proof (sweep _ _ _ _ false _ H2 U2 C X2 ltac:(discriminate) post t2 R2 E) as W2.
 exact (conj W2 Endpoints).
Qed.
Lemma quiet start env s j : DutTrace.legal start env s (S (S (S j))) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 valid (fst (s (S (S j)))) final /\ forallb (marked final) targets=true.
Proof. exact (quiet_generic _ _ _ _ _ (prepared locations) verified). Qed.
End ResetPathTrace.
