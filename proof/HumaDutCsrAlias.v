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

From Huma Require Import HumaDutFrame.
Import Frame.
Module CsrAlias.
Section Driver.
Context {d st : State} (H : observed d st).
Lemma driven p n k i a :
  located p n k 1 ->
  row_at outputs 0 i = Some (eqn a (node k)) ->
  sfind a st = sfind k st.
Proof.
  intros T Q.
  destruct (typed _ _ H _ _ _ _ T) as [W [x [[B C] X]]].
  rewrite X. refine (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H)
    Q eq_refl (output_decl _ _ H _ _ _ Q) _).
  unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr sfbits].
  unfold rd in W. rewrite W, X. change (x < 2) in C.
  assert (x=0 \/ x=1) as [-> | ->] by lia; reflexivity.
Qed.
Lemma shared p n k i j a b :
  located p n k 1 ->
  row_at outputs 0 i = Some (eqn a (node k)) ->
  row_at outputs 0 j = Some (eqn b (node k)) ->
  sfind a st = sfind b st.
Proof. intros T A B. now rewrite (driven _ _ _ _ _ T A), (driven _ _ _ _ _ T B). Qed.
Lemma same_ports g v h w :
  sfind g st = sfind h st -> sfind v st = sfind w st ->
  (Forall (DutTrace.guarded st) [(g,v)] <-> Forall (DutTrace.guarded st) [(h,w)]).
Proof.
  intros A B. unfold DutTrace.guarded,DutTrace.signal.
  rewrite !Forall_cons_iff. cbn [fst snd]. now rewrite A,B.
Qed.
End Driver.
Definition pairs := [(33,49);(38,50);(37,51)]%nat.
Theorem aliases start env snapshots k i j :
  DutTrace.legal start env snapshots k ->
  In (i,j) pairs ->
  (Forall (DutTrace.guarded (fst (snapshots k))) (nth i checker_ports []) <->
   Forall (DutTrace.guarded (fst (snapshots k))) (nth j checker_ports [])).
Proof.
  intros L A. destruct (at_edge _ _ _ _ L) as [d H].
  destruct A as [A|[A|[A|[]]]]; inversion A; subst; cbn [nth checker_ports]; apply same_ports.
  - apply (shared H 115%nat 28%nat 334309 66%nat 98%nat); vm_compute; repeat split.
  - apply (shared H 837%nat 656%nat 103556 67%nat 99%nat); vm_compute; repeat split.
  - apply (shared H 115%nat 28%nat 334309 76%nat 100%nat); vm_compute; repeat split.
  - apply (shared H 835%nat 209%nat 103558 77%nat 101%nat); vm_compute; repeat split.
  - apply (shared H 115%nat 28%nat 334309 74%nat 102%nat); vm_compute; repeat split.
  - apply (shared H 835%nat 210%nat 103579 75%nat 103%nat); vm_compute; repeat split.
Qed.
End CsrAlias.
