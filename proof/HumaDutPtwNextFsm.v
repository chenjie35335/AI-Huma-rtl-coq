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
Module PtwFsm.

Record storage := Path { out_q:link; next_d:link; masked:link; unk:link; held:link; data:link }.
Definition connected c w :=
  saves (out_q c) w (next_d c) /\ drives (next_d c) w (keep w (op (masked c))) /\
  drives (masked c) w (VExprCond (node 2) (op (held c)) (op (unk c))) /\
  input_at (id (unk c)) (page (unk c)) (idx (unk c)) /\
  drives (held c) w (VExprCond (RV.lit 1 1) (op (data c)) (op (out_q c))).
Definition fsm := Path (L 271573 874 321) (L 328434 820 343) (L 328428 820 192)
  (L 381092 8 496) (L 328427 820 41) (L 177509 819 865).
Definition rid := Path (L 271571 874 319) (L 328430 811 93) (L 328420 811 3)
  (L 381088 8 492) (L 328419 810 74) (L 328492 809 572).
Lemma wires : connected fsm 3 /\ connected rid 4.
Proof. vm_compute; repeat split. Qed.
Lemma capture d st other after en c w x :
  observed d st -> routed d st -> rd d st 2 = value 1 (Z.b2z en) ->
  observed other st -> DutEdge.updates other st after ->
  connected c w -> 0<w -> good d st w (op (data c)) x ->
  word after (id (out_q c)) = if en then x else 0.
Proof.
  intros H U R J D (L0 & L1 & A & B & C) W [X S].
  pose proof (width_of _ _ _ L1) as K.
  assert (T:atwidth (out_q c) w) by (unfold atwidth,located;rewrite L0;split;reflexivity).
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [_ Old].
  assert (Y:exists y, 0<=y<2^w /\ rd d st (id (masked c)) = value w y /\ (en=true -> y=x)).
  { destruct en.
    - exists x. split; [exact X|]. split; [|auto].
      pose proof (mux_value d st H _ _ _ _ (RV.lit 1 1) _ _ x C W X eq_refl S (ex_intro _ _ Old)) as V.
      exact (mux_value d st H _ _ _ _ (node 2) _ _ x A W X R V (U _ _ _ B)).
    - destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A)) as [Y V].
      eexists. split; [exact Y|]. split; [exact V|discriminate]. }
  destruct Y as (y & Y & V & Eq).
  pose proof (masked_value d st H _ w (op (masked c)) en y L1 W Y R V) as P.
  rewrite (proj1 (typed _ _ H _ _ _ _ K)) in P.
  unfold word. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ J D L0 K W),P.
  destruct en; [exact (Eq eq_refl)|reflexivity].
Qed.
Definition current_id st := if grant st then granted_id st else request st.
Theorem step start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:= fst (snaps j) in let after:=fst (snaps (S j)) in
  let en:=flag (env j) reset_n_id in
  state after = (if en then next_state st else 0) /\
  request after = (if en then current_id st else 0) /\
  before st = (if start_walk st then 1 else state st).
Proof.
  intros L st after en. destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros f i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=f) in T. subst f.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }
  split.
  - exact (capture d st a0 after en fsm 3 _ H U R J D (proj1 wires) ltac:(lia) (invalidate _ _ H U)).
  - split; [|exact (begin_cycle _ _ H)].
    apply (capture d st a0 after en rid 4 _ H U R J D (proj2 wires) ltac:(lia)).
    exact (LoadLogic.mux _ _ H 328492 809 572 4 177408 (node 271578) (node 271571) _ _ _
      ltac:(vm_compute;reflexivity) ltac:(lia) (grant_read _ _ H)
      (PhysicalPc.get _ _ H 271578 4 874 326 ltac:(vm_compute;auto))
      (PhysicalPc.get _ _ H 271571 4 874 319 ltac:(vm_compute;auto))).
Qed.
End PtwFsm.
