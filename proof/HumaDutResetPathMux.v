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
Module ResetPathMux.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ResetEval ResetPropagate ResetPaths.
Section Circuit.
Variables (d st inp:State) (m:store) (t:trie).
Hypotheses (H:observed d st) (C:consistent m) (F:valid st t)
 (I:forall p n e,row_at inputs p n=Some e -> rd d st (RV.lhs e)=sfind (RV.lhs e) inp)
 (D:forall p n e,row_at inputs p n=Some e -> DutTrace.defined inp e)
 (R:DutTrace.signal inp reset_n_id 1 1).
Lemma read k w:typed m k w=true -> marked t k=true -> rd d st k=value w 0.
Proof.
 unfold typed. destruct (get m k) as [[[p n] [j u clk [a|] x]]|] eqn:E;try discriminate.
 intros W A. apply Z.eqb_eq in W. subst u.
 destruct (C _ _ _ _ E) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
 destruct (Frame.lookup _ _ H _ _ _ Row) as [G [v [_ V]]]. cbn [RV.lhs RV.width] in V.
 rewrite Frame.read_eq by exact G. rewrite V. pose proof (F k A) as Y. unfold word in Y. rewrite V in Y.
 change (v=0) in Y. now subst v.
Qed.
Lemma source x:input_ok x=true -> exists v,rd d st (pin x)=value (width x) v.
Proof.
 unfold input_ok. destruct (row_at inputs _ _) as [[j w clk [a|] y]|] eqn:A;try discriminate.
 intros T. apply andb_true_iff in T as [K W]. apply Z.eqb_eq in K,W. subst j w.
 destruct (D _ _ _ A) as [v [_ V]]. exists v. exact (eq_trans (I _ _ _ A) V).
Qed.
Lemma deliver k x: shape m k x=true ->
 ev d st (RV.resize (width x) (expr x))=value (width x) 0 -> word st k=0.
Proof.
 unfold shape. destruct (get m k) as [[[p n] [j w [] [a|] y]]|] eqn:E;try discriminate.
 intros A V. apply andb_true_iff in A as [W Y]. apply Z.eqb_eq in W. subst w.
 apply ExDivShape.same_ok in Y. subst y. destruct (C _ _ _ _ E) as [Row Eq]. cbn [RV.lhs] in Eq. subst j.
 pose proof (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) Row eq_refl
   (proj1 (Frame.lookup _ _ H _ _ _ Row)) V) as G.
 cbn [RV.lhs] in G. unfold word. now rewrite G.
Qed.
Lemma bypass k x:check m t k x=true -> word st k=0.
Proof.
 unfold check. intros T. repeat rewrite andb_true_iff in T.
 destruct T as [[[[[Q A] B] J] G] W]. apply deliver in G;[exact G|].
 destruct (source _ J) as [v V]. pose proof (read _ _ A B) as Z.
 repeat rewrite orb_true_iff in W. repeat rewrite Z.eqb_eq in W.
 unfold expr. destruct (ctl x=?2) eqn:P.
 - assert (Y:rd d st 2=value 1 1) by exact (eq_trans (I _ _ _ Retire.reset_row) (proj2 R)).
   unfold RV.resize,RV.cast,ev,ref. cbn [evalExpr]. unfold rd in V,Z,Y. rewrite V,Z,Y.
   destruct W as [[W|W]|W];rewrite W;reflexivity.
 - apply andb_true_iff in Q as [U L]. pose proof (read _ _ U L) as Y.
   unfold RV.resize,RV.cast,ev,ref. cbn [evalExpr]. unfold rd in V,Z,Y. rewrite V,Z,Y.
   destruct W as [[W|W]|W];rewrite W;reflexivity.
Qed.
End Circuit.
End ResetPathMux.
