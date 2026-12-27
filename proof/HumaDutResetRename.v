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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore HumaDutCsrIrq
 HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneHead HumaDutRobDoneCursor.
Module ResetRename.
Import Bus Frame NativeStore LoadLogic.
Lemma rename_zero start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 DutTrace.signal (env j) reset_n_id 1 0 -> word (fst (snapshots (S j))) 256533=0.
Proof.
 intros L R. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [G [A _]]].
 pose (st:=fst (snapshots j)).
 assert (B:PhysicalGuard.read f st 2 false) by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
 destruct (typed f st G 648 44 330490 8 ltac:(vm_compute;auto)) as [Y [v [V F]]].
 assert (Gate : row_at cells 649 155=Some (assignment 330487 8
   (VExprCond (node 2) (node 330490) (RV.lit 8 0)))) by (vm_compute;reflexivity).
 assert (Loc : located 649 155 330487 8) by (unfold located;rewrite Gate;split;reflexivity).
 pose proof (RobHead.g f st G 330487 649 155 8 (node 330490) 0 false v
    Gate ltac:(lia) B ltac:(lia) V (eq_trans Y F)) as W.
 rewrite (proj1 (typed f st G 649 155 330487 8 Loc)) in W.
 rewrite (RobCursor.capture d st _ 256533 8 330487 863 451 649 155 H U
   ltac:(vm_compute;reflexivity) Loc ltac:(lia)).
 unfold word. rewrite W. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Definition sel k i :=tap_expr 1 (Tap k 8 (Some i) 0 0).
Lemma low_gate k p n i a r q t u (b:bool) :
 located t u a 8 -> word st a=0 -> 0<=i<8 -> located r q k 1 ->
 forall x, row_at cells p n=Some (eqn x (VExprBinOp (if b then VBinBAnd else VBinLAnd)
  (sel a i) (node k))) -> rd d st x=value 1 0.
Proof.
 intros L Z I M x T.
 pose proof (proj2 (good_tap d st H 1 (Tap a 8 (Some i) t u)
   ltac:(lia) ltac:(split;[exact L|cbn;lia]))) as V.
 cbn [pick key offset] in V. rewrite Z in V. unfold bitSlice in V.
 rewrite Z.shiftr_0_l,Z.land_0_l in V.
 pose proof (tap_bit d st H _ _ _ M) as S.
 apply (compute _ _ H _ _ _ _ _ _ T).
 change (ev d st (sel a i)=value 1 0) in V.
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
 unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in S. rewrite S.
 destruct b,(flag st k);reflexivity.
Qed.
Lemma propagate l r x y z i j p n a :
 rd d st l=value 1 0 -> rd d st r=value 1 0 ->
 row_at cells 525 i=Some (eqn x (VExprCond (node 223849) (node l) (node r))) ->
 row_at cells 527 j=Some (eqn y (VExprBinOp VBinLAnd (node 7227) (node x))) ->
 row_at cells p n=Some (eqn z (VExprCond (node 2) (node y) (RV.lit 1 0))) ->
 PhysicalGuard.read d st 2 a -> rd d st z=value 1 0.
Proof.
 intros L R E F G A.
 assert (B:PhysicalGuard.read d st x false).
 { pose proof (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) as T.
   apply (compute _ _ H _ _ _ _ _ _ E).
   unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in L,R.
   unfold PhysicalGuard.read in T. rewrite L,R,T. destruct (flag st 223849);reflexivity. }
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ F
    (tap_bit d st H 7227 295 59 ltac:(vm_compute;auto)) B) as C.
 rewrite andb_false_r in C. destruct a;exact (RobHead.g d st H _ _ _ _ _ _ _ 0 G ltac:(lia) A ltac:(lia) ltac:(lia) C).
Qed.
End Logic.
End ResetRename.
