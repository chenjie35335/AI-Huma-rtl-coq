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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutWbBase HumaDutNoWrite HumaDutInterrupt HumaDutReadTrace.
Module NoWriteTrace.
Lemma empty st v : word st 225341 = 0 -> ResultPath.destination st v = 0.
Proof. destruct v;[auto|reflexivity]. Qed.
Lemma zero start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> NoWrite.skip (FetchLine.instruction prev i) = true ->
  DutTrace.signal st 100712 5 0.
Proof.
  intros L st prev i A K.
  pose proof (proj1 (ResultPath.on_trace _ _ _ _ L)) as R.
  pose proof (proj1 (ResultRd.decode _ _ _ _ L A)) as D.
  fold st in R,D. rewrite empty in R; [exact R|]. rewrite D.
  destruct (ResultRd.supplied st) eqn:S;[|reflexivity].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (NoWrite.supplied d st H S) as C.
  unfold ResultRd.supplied in S. apply andb_true_iff in S as [E _].
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st prev in X. rewrite Y,X in C. rewrite Y,X.
  unfold NoWrite.skip in K. rewrite C in K. cbn [negb orb] in K. apply Z.eqb_eq in K.
  exact K.
Qed.
Lemma off d st : observed d st -> DutTrace.signal st 100712 5 0 ->
  PhysicalGuard.read d st 207943 false.
Proof.
  intros H Z. destruct H as [C O D P K].
  pose proof (read_at d st (Build_observed _ _ C O D P K) 100712 5 843 442 0 ltac:(vm_compute;auto) Z) as A.
  pose proof (WbBase.nonzero d st C D 843%nat 479%nat 207940 100712 0 ltac:(vm_compute;reflexivity) ltac:(lia) A) as NA.
  destruct (PhysicalGuard.at_bit d st D 207939 832%nat 478%nat ltac:(vm_compute;reflexivity)) as [b B].
  pose proof (PhysicalGuard.and_pin d st C D 207943 207939 207940 843%nat 546%nat _ _
    ltac:(vm_compute;reflexivity) B NA) as W.
  now rewrite andb_false_r in W.
Qed.
Lemma gates d st : observed d st -> PhysicalGuard.read d st 207943 false ->
  forall n, (68<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros [C O D P K] F n N.
  assert (n=68%nat \/ n=69%nat \/ n=70%nat) as [-> | [-> | ->]] by lia.
  all: constructor; [intro H;exfalso|constructor].
  - exact (Bool.diff_false_true (WB.gate_write _ _ C O D P 362482 334308 103859 843%nat 656%nat 136%nat 843%nat 619%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F H)).
  - exact (Bool.diff_false_true (WB.gate_write _ _ C O D P 362484 334307 103884 843%nat 657%nat 138%nat 843%nat 620%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F H)).
  - exact (Bool.diff_false_true (WB.gate_write _ _ C O D P 362486 334307 103884 843%nat 657%nat 140%nat 843%nat 620%nat _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) F H)).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  NoWrite.skip (FetchLine.instruction prev i) = true ->
  forall n, (67<=n<=70)%nat ->
  (n=67%nat -> Priority.event (env j) (env (S j)) prev i -> RobMask.writes prev i = false) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i K n N W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  - pose proof (zero _ _ _ _ L A K) as Z.
    destruct (Nat.eq_dec n 67) as [B|B].
    + pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
      pose proof (RobMask.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)
        (proj1 (Slots.on_trace _ _ _ _ L)) (proj2 (proj2 E))) as M.
      refine (Interrupt.writes _ _ _ _ L E _ n N).
      intros trap addr y T X Y. fold prev in M. fold prev i.
      rewrite M,(W B E),(Retire.unique _ _ _ _ _ X Z).
      destruct trap;split;[reflexivity|intro F;exfalso;apply F;reflexivity|
        reflexivity|intro F;exfalso;apply F;reflexivity].
    + exact (gates d st H (off d st H Z) n ltac:(lia)).
  - apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
    apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
    change (n<71)%nat. lia.
Qed.
End NoWriteTrace.
