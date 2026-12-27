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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
Module PtwSave.
Definition record st c := word st (id (flop (regs c))).
Definition cancelled st c := flag st (id (cancel c)).
Definition released st c := flag st (id (free c)).
Definition push st c := bitSlice (word st 328458) (channel c) (channel c + 1) =? 1.
Definition incoming st c :=
  if cancelled st c then 0 else if push st c then response st
  else if released st c then 0 else record st c.
Section Circuit.
Variables d st : State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation G l x := (good d st 130 (op l) x).
Local Notation E e b := (ev d st e = value 1 (Z.b2z b)).
Lemma enable q e a x v :
  enabled q e a x -> E e true -> G a v -> G q v.
Proof.
  intros [T I] C [W V]. split;[exact W|].
  exact (mux_value _ _ H _ _ _ _ _ _ _ _ T ltac:(lia) W C V (U _ _ _ I)).
Qed.
Lemma off q e a x v :
  hidden q e x a -> E e false -> G a v -> G q v.
Proof.
  intros [T I] C [W V]. destruct (U _ _ _ I) as [u X].
  split;[exact W|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same;[lia|exact W|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite C,V. unfold ev,op,node. cbn [evalExpr]. unfold rd in X. rewrite X. reflexivity.
Qed.
Lemma choose q e y n v : drives q 130 (VExprCond e (node 199987) (op n)) ->
  E e y -> G n v -> G q (if y then response st else v).
Proof.
  intros T C [W V].
  destruct (PhysicalPc.get _ _ H 199987 130 811 428 ltac:(vm_compute;auto)) as [A B].
  fold (response st) in A,B.
  assert (M:0<=(if y then response st else v)<2^130) by (destruct y;assumption).
  split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same; [lia|exact M|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite C,V. unfold ev,node. cbn [evalExpr]. unfold rd in B. rewrite B. destruct y;reflexivity.
Qed.
Lemma drop q f t y v :
  zeroed q f t -> E (op f) y -> G t v -> G q (if y then 0 else v).
Proof.
  intros T C V. exact (LoadLogic.mux _ _ H _ _ _ _ (id f) (RV.lit 130 0) (op t) y 0 v
    T ltac:(lia) C ltac:(split;[lia|reflexivity]) V).
Qed.
Lemma path c : wired c -> rd d st 2 = value 1 1 ->
  G (src (regs c)) (incoming st c).
Proof.
  intros (Base & C & F & T & Clear & H1 & H2 & E1 & E2 & Sel & H3 & E3 & E4 & Last) R.
  pose proof (tap_bit _ _ H _ _ _ C) as X. fold (cancelled st c) in X.
  pose proof (tap_bit _ _ H _ _ _ F) as Y. fold (released st c) in Y.
  pose proof (RobFlags.bit_at _ _ H _ T) as Z0.
  change (E (ctl (channel c)) (push st c)) in Z0.
  unfold incoming. destruct (cancelled st c).
  - exact (drop _ _ _ true _ Last X (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 E4)))).
  - apply (drop _ _ _ false _ Last X).
    apply (enable _ _ _ _ _ E4 R). apply (enable _ _ _ _ _ E3 eq_refl).
    apply (off _ _ _ _ _ H3 X).
    destruct (push st c).
    + exact (choose _ _ true _ _ Sel Z0 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 E2)))).
    + apply (choose _ _ false _ _ Sel Z0).
      apply (enable _ _ _ _ _ E2 R). apply (enable _ _ _ _ _ E1 eq_refl).
      apply (off _ _ _ _ _ H2 X). apply (off _ _ _ _ _ H1 Z0).
      apply (drop _ _ _ _ _ Clear Y).
      assert (T0:atwidth (flop (regs c)) 130) by
        (unfold atwidth,located;rewrite (proj1 Base);split;reflexivity).
      exact (PhysicalPc.get _ _ H _ _ _ _ T0).
Qed.
End Circuit.

Lemma edge d st other after en c : observed d st -> routed d st ->
  rd d st 2 = value 1 (Z.b2z en) -> observed other st -> DutEdge.updates other st after ->
  wired c -> record after c = if en then incoming st c else 0.
Proof.
  intros H U R J D W. pose proof (proj1 W) as C.
  destruct en.
  - exact (advance d st other after true H U R J D (regs c) 130 _ C ltac:(lia) (path _ _ H U _ W R)).
  - assert (Loc:atwidth (src (regs c)) 130).
    { destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Last).
      exact (width_of _ _ _ Last). }
    exact (advance d st other after false H U R J D (regs c) 130 _ C ltac:(lia)
      (PhysicalPc.get _ _ H _ _ _ _ Loc)).
Qed.
Theorem update start env snaps j c :
  DutTrace.legal start env snaps (S j) -> wired c ->
  record (fst (snaps (S j))) c =
    if flag (env j) reset_n_id then incoming (fst (snaps j)) c else 0.
Proof.
  intros L W. destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  refine (edge d _ a0 _ _ c H _ _ J D W).
  - intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h u b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X).
  - destruct (Q _ _ _ Retire.reset_row) as [v [X V]].
    change (0 <= v < 2) in X. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d (fst (snaps j)) 2 = sfind 2 (env j)) in Z0.
    unfold flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity.
Qed.

Lemma push_hit d st c : observed d st -> push st c = true -> hit st = true.
Proof.
  intros H A. pose proof (land d st H 177501 817 729 (node 177479) (node 177500) (hit st) _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177479 812 389 ltac:(vm_compute;auto))
    (tap_bit _ _ H 177500 817 647 ltac:(vm_compute;auto))) as T.
  destruct (hit st);[reflexivity|].
  destruct (LoadLogic.mux d st H 328458 817 812 2 177501 (node 177503) (RV.lit 2 0)
    false _ 0 ltac:(vm_compute;reflexivity) ltac:(lia) T
    (PhysicalPc.get _ _ H 177503 2 807 427 ltac:(vm_compute;auto))
    ltac:(split;[lia|reflexivity])) as [_ V].
  change (rd d st 328458 = value 2 0) in V.
  rewrite (proj1 (typed _ _ H 817 812 328458 2 ltac:(vm_compute;auto))) in V.
  unfold push,word in A. rewrite V in A. cbn [value bits hbits zof] in A.
  unfold bitSlice in A. rewrite Z.shiftr_0_l,Z.land_0_l in A. discriminate.
Qed.
End PtwSave.
