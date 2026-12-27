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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRecovery HumaDutRobDoneCursor
 HumaDutRobDoneHistory HumaDutRobDoneProgress HumaDutRobDoneSurvival HumaDutRobDoneLaunch
 HumaDutStateNextLocal HumaDutWbRobRetained HumaDutWbRobEdge.
Module RobSurvivor.
Lemma member st n : (n<128)%nat ->
  (StateNextLocal.in_window st n <-> RobRecover.live st n).
Proof.
  intro N. unfold StateNextLocal.in_window,RobRecover.live,RobProgress.address.
  set (h:=RobCursor.head st).
  assert (M:0<=Z.of_nat n<128) by lia.
  split.
  - intro W. exists ((Z.of_nat n-h) mod 128).
    split;[split;[apply Z.mod_pos_bound;lia|exact W]|].
    rewrite Z.add_mod_idemp_r by lia.
    replace (h+(Z.of_nat n-h)) with (Z.of_nat n) by lia.
    apply Z.mod_small;exact M.
  - intros [x [[P L] E]]. rewrite <- E,Zminus_mod_idemp_l,Z.add_simpl_l by lia.
    destruct (Z_lt_ge_dec x 128).
    + now rewrite Z.mod_small by lia.
    + pose proof (Z.mod_pos_bound x 128 ltac:(lia)). lia.
Qed.
Theorem survivor start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots j) in
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    RobRecover.repair st -> RobRecover.in_window st) ->
  StateNextLocal.survivor st (fst (snapshots (S j))).
Proof.
  intros L st D n N R W. apply (proj2 (member st n N)).
  destruct (RobOrigin.back _ _ _ _ n L (conj N (proj1 (member _ n N) W)))
    as [Run [_ [[[_ Q] _]|[A|[P [Bad _]]]]]].
  - exact Q.
  - fold st in A. congruence.
  - pose proof (D Run P) as Y. unfold RobRecover.in_window in Y. fold st in Bad. lia.
Qed.
Theorem all_steps start env snapshots j :
  DutTrace.legal start env snapshots j ->
  RobHistory.redirects env snapshots j ->
  forall p, (p<j)%nat -> StateNextLocal.survivor (fst (snapshots p)) (fst (snapshots (S p))).
Proof.
  intros L D p I. exact (survivor _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S p) L I) (D p I)).
Qed.
Theorem from_branch start env snapshots j :
  DutTrace.legal start env snapshots j ->
  RobSurvival.branch_contract env snapshots j ->
  forall p, (p<j)%nat -> StateNextLocal.survivor (fst (snapshots p)) (fst (snapshots (S p))).
Proof. intros L B. exact (all_steps _ _ _ _ L (RobSurvival.redirects _ _ _ _ L B)). Qed.
Theorem from_launch start env snapshots j :
  DutTrace.legal start env snapshots j ->
  RobLaunch.contract env snapshots j ->
  forall p, (p<j)%nat -> StateNextLocal.survivor (fst (snapshots p)) (fst (snapshots (S p))).
Proof. intros L B. exact (all_steps _ _ _ _ L (RobLaunch.redirects _ _ _ _ L B)). Qed.
End RobSurvivor.
