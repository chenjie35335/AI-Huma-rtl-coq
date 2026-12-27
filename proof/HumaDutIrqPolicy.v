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
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutIrqSources HumaDutIrqWinner HumaDutIrqWindow HumaDutIrqRoute
 HumaDutPriority HumaDutModeRef HumaDutIrqVector HumaDutInterrupt HumaDutCsrEvent HumaDutIrqExact
 HumaDutModePolicy HumaDutDirectTrap HumaDutVector HumaDutRetirement HumaDutBankRead.
Module IrqPolicy.
Import PhysicalEvent.
Definition arbitration old st :=
  IrqWinner.admits old /\
  (CsrIrq.taken old = false -> CsrIrq.synchronous old = flag st 99521).
Definition route old st i :=
  if CsrIrq.taken old then IrqExact.aligned old else ModePolicy.route old st i.
Definition paths old st i :=
  if CsrIrq.taken old then Vector.direct old \/
    (Vector.tv old mod 4 = 1 /\ IrqSources.domain old = true) \/ DirectTrap.paths old st i
  else DirectTrap.paths old st i.
Theorem reduce start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  arbitration old st -> route old st i -> paths old st i ->
  CsrIrq.arbitration old st /\ ModePolicy.route old st i /\ DirectTrap.paths old st i.
Proof.
  intros L old st E [A S] R P.
  split;[exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) A) S)|].
  unfold route in R. unfold paths in P.
  destruct (CsrIrq.taken old) eqn:T;[|exact (conj R P)].
  split.
  - destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
    unfold ModePolicy.route. rewrite T,(IrqTarget.machine d old H T).
    exact (proj2 (IrqExact.route _ _ _ _ i L E T) R).
  - destruct P as [D|[[V B]|F]];[| |exact F];unfold DirectTrap.paths;rewrite T.
    + now left.
    + right;left. exact (conj V (proj2 (proj2 (IrqExact.exact_domain _ _ _ _ i L E T) B))).
Qed.
Definition covered old n :=
  Retirement.irq_port n \/
  (n=27%nat /\ IrqExact.aligned old) \/
  (n=24%nat /\ ((Vector.direct old /\ IrqExact.aligned old) \/
                 (Vector.tv old mod 4 = 1 /\ IrqSources.domain old = true))).
Theorem interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> forall n, covered old n -> passes st n.
Proof.
  intros L old st T n N.
  apply (when_active _ _ _ _ n L ltac:(unfold covered,Retirement.irq_port,BankRead.checked in N;lia)).
  intro A. pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  pose proof (IrqExact.accepted _ _ _ _ _ L E T) as B.
  pose proof (proj2 (IrqExact.route _ _ _ _ _ L E T)) as R.
  destruct N as [N|[[-> K]|[-> [[D K]|[V Q]]]]].
  - exact (Retirement.interrupt _ _ _ _ L B n N).
  - exact (DirectTrap.interrupt _ _ _ _ L B (R K) 27%nat (or_intror (or_introl eq_refl))).
  - exact (DirectTrap.interrupt _ _ _ _ L B (R K) 24%nat
      (or_intror (or_intror (conj eq_refl (or_introl D))))).
  - destruct (proj2 (IrqExact.exact_domain _ _ _ _ _ L E T) Q) as [U C].
    exact (DirectTrap.interrupt _ _ _ _ L B U 24%nat
      (or_intror (or_intror (conj eq_refl (or_intror (conj V C)))))).
Qed.
End IrqPolicy.
