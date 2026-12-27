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
From Huma Require Import HumaDutRead HumaDutPrfStep HumaDutUStep HumaDutRdStep HumaDutIrqPolicy
  HumaDutIrqExact HumaDutDestTrace HumaDutTrapEffects.
Module GprTrace.
Definition sources prev st i :=
  LoadDecode.accepted st = true -> NoWrite.insn prev i = FetchLine.instruction prev i.
Definition destination (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  IrqPolicy.arbitration prev st /\
  if CsrIrq.synchronous prev then TrapEffects.decoder prev else PrfStep.contract snapshots j i.
Definition needs snapshots j i n :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  n<>62%nat -> n<>64%nat -> (CsrIrq.taken prev = false ->
    ((n<=66)%nat \/ CsrIrq.synchronous prev = false -> sources prev st i) /\
    ((67<=n)%nat -> destination snapshots j i)).
Lemma wb start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i -> CsrIrq.taken prev = false ->
  (CsrIrq.synchronous prev = false -> sources prev st i) ->
  destination snapshots j i -> Commit.writes prev st i.
Proof.
  intros L st prev i E T M [[Q S] V].
  assert (C:CsrIrq.arbitration prev st) by exact (conj (proj2 (IrqExact.presence_iff _ _ _ _ i L E) Q) S).
  pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
  assert (W:Commit.writes prev st i).
  { fold prev in V. destruct (CsrIrq.synchronous prev) eqn:Y.
    - refine (TrapEffects.no_write _ _ _ _ L E C _ V). change (LdEnable.trap prev = true). unfold LdEnable.trap. rewrite T,Y. reflexivity.
    - destruct (Frame.at_edge _ _ _ _ L) as [d H].
      assert (F:PhysicalChecker.matching prev st i) by
        (intros _;exact (M eq_refl (RdStep.accepted d st prev H A C T Y))).
      apply (WritePath.reduce _ _ _ _ L E F).
      apply (RobWrite.writeback _ _ _ _ L E C).
      apply (NoWrite.reduce _ _ _ _ L A (fun _ => F)).
      apply (RdStep.reduce _ _ _ _ L A C (fun _ => F)).
      apply (proj1 (UStep.equivalent _ _ _ _ L A C (fun _ => F))).
      exact (proj1 (PrfStep.equivalent _ _ _ _ i L) V). }
  exact W.
Qed.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (62<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> needs snapshots j i n) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i N K.
  destruct (Nat.eq_dec n 62) as [->|N1];[exact (proj1 (DutRead.x0 _ _ _ _ L))|].
  destruct (Nat.eq_dec n 64) as [->|N2];[exact (proj2 (DutRead.x0 _ _ _ _ L))|].
  destruct (CsrIrq.taken prev) eqn:T.
  - exact (IrqPolicy.interrupt _ _ _ _ L T n (or_introl (or_intror (or_intror (or_intror N))))).
  - destruct (le_dec n 66) as [R|R].
    + refine (ReadTrace.on_trace _ _ _ _ L _ n ltac:(lia)). intros A F.
      pose proof (proj1 (K (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) N1 N2 T) (or_introl R) F) as B.
      rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff).
      rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))). exact B.
    + destruct (Frame.at_edge _ _ _ _ L) as [d H].
      destruct (ReadTrace.active_dec d st H) as [A|D0].
      2: { apply Forall_forall. intros p P.
           apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L D0) p).
           apply in_concat. exists (nth n checker_ports []). split;[apply nth_In;cbn [checker_ports List.length];lia|exact P]. }
      pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
      destruct (K E N1 N2 T) as [M D]. exact (Interrupt.writes _ _ _ _ L E
        (wb _ _ _ _ L E T (fun S => M (or_intror S)) (D ltac:(lia))) n ltac:(lia)).
Qed.
End GprTrace.
