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
Module PtwLevel.
Definition saved := Bank (L 271569 874 317) (L 328429 817 306) (L 328418 817 218)
  (L 381087 8 491) (L 328417 817 126) (L 328410 817 34) (L 328408 816 581)
  (L 328409 816 814) (L 381082 8 486) (L 381081 8 485).
Lemma level_row : circuit saved 1.
Proof. vm_compute;repeat split. Qed.

Lemma transition d st other after en :
  observed d st -> routed d st -> rd d st 2 = value 1 (Z.b2z en) ->
  observed other st -> DutEdge.updates other st after ->
  (en = true -> word st 271569 = 0) -> word after 271569 = 0.
Proof.
  intros H U R J D I.
  pose proof (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto)) as T.
  assert (Sub : good d st 1 (node 177511) (Z.b2z (negb (top st)))).
  { split; [destruct (top st);cbn;lia|].
    apply (compute d st H 177511 1 811 427
      (VExprBinOp VBinSub (node 177481) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in T.
    rewrite T. unfold top. destruct (flag st 177481);reflexivity. }
  pose proof (LoadLogic.mux d st H 328408 816 581 1 177502 (node 177511) (node 271569)
    (go st) _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 177502 816 220 ltac:(vm_compute;auto)) Sub
    (PhysicalPc.get _ _ H 271569 1 874 317 ltac:(vm_compute;auto))) as V.
  pose proof (advance d st other after en H U R J D saved 1 _ level_row ltac:(lia) V) as Next.
  change (word after (id (flop saved)) = 0).
  rewrite Next. destruct en;[|reflexivity].
  destruct (decision _ _ H U) as [P G].
  rewrite G,P,(I eq_refl). destruct (hit st),(top st),(HumaWalkChecker.dut_descend (raw st));reflexivity.
Qed.

Theorem bottom start env snaps j :
  DutTrace.legal start env snaps (S j) -> word (fst (snaps (S j))) 271569 = 0.
Proof.
  induction j as [|j IH]; intro L;
    destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]];
    destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]];
    destruct (Q _ _ _ Retire.reset_row) as [v [W V]];
    destruct (ReadZero.bool1 _ W) as [en E]; rewrite E in V;
    refine (transition d _ a0 _ en H _ (eq_trans (K _ _ _ Retire.reset_row) V) J D _).
  1,3: intros f i n T; unfold input_at in T;
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:Y; [|contradiction];
    destruct addr; [contradiction|]; change (h=f) in T; subst f;
    destruct (Q _ _ _ Y) as [u [_ X]]; eexists; exact (eq_trans (K _ _ _ Y) X).
  - intros ->. destruct L as (m & ins & outs & rows & M & I & O & T & _ & [_ Reset] & _).
    change (sfind reset_n_id (env 0%nat) = value 1 1) in V. rewrite Reset in V. discriminate.
  - intro. apply IH. exact (DutEdge.previous _ _ _ _ L).
Qed.
End PtwLevel.
