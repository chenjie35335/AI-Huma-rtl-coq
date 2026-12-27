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
From Huma Require Import HumaDutStq HumaDutRobDoneBankMap HumaDutRobDoneAllocation
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneIndex HumaDutReadZero
 HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutRobDoneEnqueue
 HumaDutRobDoneOccupancy.
Module RobRetention.
Definition pin n := Stq.id (RobBankMap.enable (n mod 8) (n/8)).
Definition tap n := ReadZero.id (WbRobRest.alloc (WbRobEdge.entry n)).
Lemma links : RobPort.each 128 (fun n => pin n =? tap n) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma replaced st n : (n<128)%nat -> WbRobEdge.replaced st n = RobAllocation.fire st n.
Proof.
  intro N. pose proof (RobPort.each_apply _ _ links n N) as T. apply Z.eqb_eq in T.
  change (flag st (tap n) = flag st (pin n)). now rewrite T.
Qed.
Lemma interval d st n : observed d st -> (n<128)%nat ->
  (WbRobEdge.replaced st n=true <-> exists r, 0<=r<RobOccupancy.incoming st /\
    RobEnqueue.target st r=Z.of_nat n).
Proof. intros H N. rewrite (replaced _ _ N). exact (RobAllocation.interval _ _ H n N). Qed.
Theorem event start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots j) in let next := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) st i ->
  forall k, (k<=i)%nat -> let n := RobPhysical.index st k in
    WbRobEdge.replaced st n = false /\
    (CsrIrq.taken st = false -> WbRobEdge.ready st n /\ WbRobEdge.ready next n).
Proof.
  intros L st next V k K n.
  destruct (proj2 (proj2 (proj2 (RobPhysical.event _ _ _ _ _ L V))) k K) as [N [_ Q]].
  assert (F:WbRobEdge.replaced st n = false).
  { rewrite (replaced _ _ N). exact (RobAllocation.event _ _ _ _ _ L V k K). }
  split; [exact F|]. intro A.
  assert (R:WbRobEdge.ready st n).
  { unfold WbRobEdge.ready. specialize (Q A). change (RobIndex.phy_pending st n=0) in Q.
    now rewrite Q. }
  exact (conj R (WbRobEdge.stable _ _ _ _ _ L N F R)).
Qed.
End RobRetention.
