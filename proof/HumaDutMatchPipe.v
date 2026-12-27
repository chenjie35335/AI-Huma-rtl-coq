From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchFtqLogic HumaDutLoadCore.
Import MatchTree MatchExtract LoadLogic.
Module MatchPipe.
Definition triple := (Z*Z*Z)%type.
Definition projection z a b := (cut z a 32,cut z b 6,cut z (b-3) 3).
Record loc := Loc { pin_id : Z; lo : Z }.
Definition slice st t n := cut (word st (pin_id t)) (lo t) n.
Record source := Source { inst:loc; group:loc; slot:loc }.
Definition packet st x := (slice st (inst x) 32,slice st (group x) 6,slice st (slot x) 3).
Definition single k := Loc k 0.
Definition hits tr o n p := seek tr o n=Some (pin_id p,lo p).
Definition fits tr a b src :=
  hits tr a 32 (inst src) /\ hits tr b 6 (group src) /\ hits tr (b-3) 3 (slot src).
Definition shape w a b := 0<w /\ 0<=a /\ a+32<=w /\ 3<=b /\ b+6<=w.
Lemma project st tr w a b src :
  well tr -> width_of_tree tr=w -> shape w a b -> fits tr a b src ->
  projection (contents st tr) a b = packet st src.
Proof.
  intros T E S [X [Y Z]]. unfold shape in S. unfold projection,packet,slice.
  rewrite (extract st tr a 32 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) X).
  rewrite (extract st tr b 6 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) Y).
  rewrite (extract st tr (b-3) 3 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) Z). reflexivity.
Qed.
Record stage := Stage {
  dest:link; fresh:tree; stale:tree; incoming:source; kept:source }.
Definition certified w a b ctl s :=
  drives (dest s) w (VExprCond (node ctl) (expr (fresh s)) (expr (stale s))) /\
  width_of_tree (fresh s) = w /\ width_of_tree (stale s) = w /\
  fits (fresh s) a b (incoming s) /\ fits (stale s) a b (kept s).
Definition correct w a b ctl s :=
  certified w a b ctl s /\ well (fresh s) /\ well (stale s).
Definition verify ps ss :=
  let db:=pages ps in forallb (fun s => ok db (fresh s) && ok db (stale s)) ss.
Lemma checked_stage w a b ctl ps ss :
  verify ps ss = true -> Forall (certified w a b ctl) ss -> Forall (correct w a b ctl) ss.
Proof.
  intros V A. apply Forall_forall. intros s I. split;[now apply (proj1 (Forall_forall _ _) A)|].
  pose proof (proj1 (forallb_forall _ _) V s I) as E. rewrite andb_true_iff in E.
  split;apply (checked ps);tauto.
Qed.
Theorem select d st w a b ctl s :
  observed d st -> shape w a b -> PhysicalGuard.read d st ctl (flag st ctl) ->
  correct w a b ctl s ->
  projection (word st (id (dest s))) a b =
    if flag st ctl then packet st (incoming s) else packet st (kept s).
Proof.
  intros H S G [[A [B [C [F K]]]] [T U]].
  pose proof (evaluate _ _ _ H T) as X. rewrite B in X.
  pose proof (evaluate _ _ _ H U) as Y. rewrite C in Y.
  pose proof (MatchFtqBus.same _ _ _ _ _
    (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ A (proj1 S) G X Y)) as E.
  rewrite E. destruct (flag st ctl);[exact (project _ _ _ _ _ _ T B S F)|exact (project _ _ _ _ _ _ U C S K)].
Qed.
End MatchPipe.
