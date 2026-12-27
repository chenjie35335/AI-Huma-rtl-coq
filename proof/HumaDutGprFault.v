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
From Huma Require Import HumaDutDestTrace HumaDutRdLookup HumaDutRdPlan HumaDutRdStep HumaDutResultGraph.
From Huma Require Import HumaDutGprAddr HumaDutNoWriteTrace HumaDutArbHistory
  HumaDutArbWriter HumaDutPrfWriter HumaDutPrf HumaDutUValue HumaDutRefBank
  HumaDutWbSelect HumaDutLdStep HumaDutResult HumaDutResultCommon.
From Huma Require Import HumaDutGprData HumaDutGprSplit HumaDutArbReplay HumaDutExLoadReplay.
From Huma Require Import HumaDutGprCommit HumaDutGprRead.
Module GprFault.
Definition blocked st := ResultRd.trapped st = true \/ LoadDecode.accepted st = false.
Lemma zero st x : blocked st -> GprAddr.rd st x = 0.
Proof.
  unfold blocked,GprAddr.rd. intros [T|A];[rewrite T|rewrite A;destruct (ResultRd.trapped st)];reflexivity.
Qed.
Lemma control prev i :
  RobFlags.exceptions prev i = true \/ RobFlags.on prev i 85 = false \/
  RobFlags.on prev i 86 = true \/ CsrIrq.taken prev = true \/
  Dest.dest prev i = 0 \/ 32 <= Dest.dest prev i ->
  RobMask.writes prev i = false.
Proof.
  unfold RobMask.writes. cbv zeta.
  intros [H|[H|[H|[H|[H|H]]]]];try (rewrite H;rewrite ?Z.eqb_refl;cbn [negb];rewrite ?andb_false_r;reflexivity).
  rewrite (proj2 (Z.ltb_ge _ _) H). apply andb_false_r.
Qed.
Theorem quiet start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (67<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> blocked st /\
    (n=67%nat -> RobMask.writes prev i = false)) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i N B. destruct (le_dec n 68) as [A|A].
  - refine (GprAddr.on_trace _ _ _ _ L n ltac:(lia) _).
    intro E. destruct (B E) as [T D]. unfold GprAddr.needs. fold prev st i.
    rewrite (zero _ _ T). destruct (Nat.eq_dec n 67) as [->|J].
    + change (WB.writes (RobMask.writes prev i) (Dest.dest prev i mod 32) = false). rewrite (D eq_refl). reflexivity.
    + rewrite (proj2 (Nat.eqb_neq _ _) J). intuition.
  - refine (GprData.on_trace _ _ _ _ n L ltac:(lia) _).
    intros E K. exfalso. exact (K (zero _ _ (proj1 (B E)))).
Qed.
Theorem rejected start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  (62<=n<=70)%nat -> LoadDecode.accepted st = false ->
  (n=67%nat -> Priority.event (env j) (env (S j)) prev i -> RobMask.writes prev i = false) ->
  PhysicalEvent.passes st n.
Proof.
  intros L prev st i N A W. destruct (le_dec n 66).
  - refine (GprRead.on_trace _ _ _ _ n L ltac:(lia) _). intros E X. change (LoadDecode.accepted st = true) in X. congruence.
  - exact (quiet _ _ _ _ n L ltac:(lia) (fun E => conj (or_intror A) (fun K => W K E))).
Qed.
End GprFault.
