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
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
Module PtwControl.
Definition choice st := flag st 177459.
Definition initial_owner st := flag st 271570.
Definition picked st c := (bitSlice (word st 328504) (channel c) (channel c+1) =? 1).
Definition client_of (b:bool) := if b then itlb else dtlb.
Definition owner_ff := Path (L 271570 874 318) (L 328433 808 231)
  (L 328426 808 72) (L 381091 8 495) (L 328425 807 429) (L 177462 807 397).

Lemma stored_bit start env snaps j c b :
  DutTrace.legal start env snaps (S j) -> connected c 1 ->
  (forall d, observed d (fst (snaps j)) -> routed d (fst (snaps j)) ->
     PhysicalGuard.read d (fst (snaps j)) (id (data c)) b) ->
  flag (fst (snaps (S j))) (id (out_q c)) = flag (env j) reset_n_id && b.
Proof.
  intros L C B. set (st:=fst (snaps j)). set (en:=flag (env j) reset_n_id).
  destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w bb addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }
  unfold flag at 1. rewrite (capture d st a0 _ en c 1 _ H U R J D C ltac:(lia)
    (ReadTree.good_bit _ _ _ _ (B d H U))).
  fold en. destruct en,b;reflexivity.
Qed.
Lemma owner_next start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  initial_owner (fst (snaps (S j))) = flag (env j) reset_n_id && owner_i (fst (snaps j)).
Proof.
  intro L. apply (stored_bit _ _ _ _ owner_ff _ L ltac:(vm_compute;repeat split)).
  intros d H _. exact (tap_bit _ _ H 177462 807 397 ltac:(vm_compute;auto)).
Qed.

Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma owner : owner_i st = if start_walk st then choice st else initial_owner st.
Proof.
  exact (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 177462 807 397 177458 177459 271570 _ _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177458 807 377 ltac:(vm_compute;auto))
    (tap_bit _ _ H 177459 807 336 ltac:(vm_compute;auto)) (tap_bit _ _ H 271570 874 318 ltac:(vm_compute;auto)))).
Qed.
Lemma idle : B 177450 (state st =? 0).
Proof.
  destruct (PhysicalPc.get _ _ H 271573 3 874 321 ltac:(vm_compute;auto)) as [W A].
  apply (compute _ _ H 177450 1 15 261 (VExprUniOp VUniNot (node 271573)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast,node,state. cbn [evalExpr]. unfold rd in A. rewrite A.
  change (0<=word st 271573<8) in W. generalize W. generalize (word st 271573).
  intros z J. assert (z=0 \/ z=1 \/ z=2 \/ z=3 \/ z=4 \/ z=5 \/ z=6 \/ z=7) by lia.
  destruct H0 as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity.
Qed.
Lemma busy : state st<>0 -> start_walk st=false.
Proof.
  intro W. pose proof idle as I. rewrite (proj2 (Z.eqb_neq _ _) W) in I.
  pose proof (land _ _ H 177452 807 316 (node 177450) (node 177453) _ _
    ltac:(vm_compute;reflexivity) I (tap_bit _ _ H 177453 807 295 ltac:(vm_compute;auto))) as A.
  pose proof (land _ _ H 177455 807 337 (node 177450) (node 177454) _ _
    ltac:(vm_compute;reflexivity) I (tap_bit _ _ H 177454 807 317 ltac:(vm_compute;auto))) as B0.
  pose proof (land _ _ H 177457 807 358 (node 177455) (node 177456) _ _
    ltac:(vm_compute;reflexivity) B0 (tap_bit _ _ H 177456 807 296 ltac:(vm_compute;auto))) as C.
  exact (ReadRoute.bit_value _ _ _ _ (lor _ _ H 177458 807 377 (node 177452) (node 177457) _ _
    ltac:(vm_compute;reflexivity) A C)).
Qed.
Lemma selected : picked st (client_of (owner_i st)) = start_walk st.
Proof.
  assert (V:good d st 2 (node 177460) (if choice st then 2 else 1)).
  { split;[destruct (choice st);lia|].
    apply (compute d st H 177460 2 807 356
      (VExprBinOp VBinShl (RV.cast 2 (RV.lit 1 1)) (VExprBinOp VBinMul (node 177459) (RV.num 1)))
      _ ltac:(vm_compute;reflexivity)).
    pose proof (tap_bit _ _ H 177459 807 336 ltac:(vm_compute;auto)) as O.
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in O.
    rewrite O. unfold choice. destruct (flag st 177459);reflexivity. }
  destruct (LoadLogic.mux d st H 328504 807 399 2 177458 (node 177460) (RV.lit 2 0)
    (start_walk st) _ 0 ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177458 807 377 ltac:(vm_compute;auto)) V
    ltac:(split;[lia|reflexivity])) as [_ M].
  unfold ev,node in M;cbn [evalExpr] in M;fold (rd d st) in M.
  rewrite (proj1 (typed _ _ H 807 399 328504 2 ltac:(vm_compute;auto))) in M.
  unfold picked,word. rewrite M,owner.
  destruct (start_walk st),(choice st),(initial_owner st);reflexivity.
Qed.
End Logic.

Theorem continuing start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  state after<>0 ->
  flag (env j) reset_n_id=true /\ next_state st<>0 /\
  start_walk after=false /\ owner_i after=owner_i st.
Proof.
  intros L st after W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (busy _ _ H W) as A. unfold after. rewrite (owner _ _ H),A,(owner_next _ _ _ _ L).
  pose proof (proj1 (step _ _ _ _ L)) as T. unfold after in W. rewrite T in W.
  destruct (flag (env j) reset_n_id);[repeat split;auto|contradiction].
Qed.
End PtwControl.
