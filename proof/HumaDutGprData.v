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
Module GprData.
Local Opaque RdLookup.lookup UValue.write ResultPath.chosen.
Definition needs (snapshots:nat->IFF) j i :=
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let x := FetchLine.instruction prev i in
  GprAddr.rd st x <> 0 -> forall y,
  UValue.write st x (prior prev i pc pc_in) = Some y ->
  ArbHistory.produces snapshots j i y.

Lemma compare d st addr y :
  observed d st -> addr <> 0 ->
  DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 99998 63 y ->
  DutTrace.signal st (WbSelect.next_id addr) 32 (y mod 2^32) ->
  DutTrace.signal st 104791 32 (y mod 2^32) ->
  forall n, (69<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros H N A R P B n K.
  pose proof (read_at d st H 100712 5 843 442 _ ltac:(vm_compute;auto) A) as U.
  pose proof (read_at d st H 99998 63 845 28 _ ltac:(vm_compute;auto) R) as Y.
  pose proof (read_at d st H 104791 32 122 688 _ ltac:(vm_compute;auto) B) as V.
  apply (Frame.pass d st H n ltac:(lia)).
  destruct H as [C O D Q Z0].
  pose proof (WbSelect.post_value d st C D addr U (proj1 A) N _ P) as Post.
  pose proof (WbBase.low32 d st y (proj1 R) Y) as Low.
  change (WbBase.pin d st 104791 32 (y mod 2^32)) in V.
  unfold WbBase.pin in V,Post.
  assert (n=69%nat \/ n=70%nat) as [-> | ->] by lia.
  - change (DutTrace.signal st 362484 1 1 -> same d st (node 104791) (low 99998 32)).
    intro. unfold same,node. cbn [evalExpr]. rewrite V,Low.
    eexists; eexists; repeat split; reflexivity.
  - change (DutTrace.signal st 362486 1 1 -> same d st (node 104791) (node 208363)).
    intro. unfold same,node. cbn [evalExpr]. rewrite V,Post.
    eexists; eexists; repeat split; reflexivity.
Qed.

Lemma disabled d st addr t :
  observed d st -> DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 100663 1 (Z.b2z t) ->
  WB.destination (negb t) addr = 0 -> PhysicalGuard.read d st 207943 false.
Proof.
  intros H A T E.
  pose proof (read_at d st H 100712 5 843 442 _ ltac:(vm_compute;auto) A) as U.
  pose proof (read_at d st H 100663 1 832 344 _ ltac:(vm_compute;auto) T) as V.
  destruct H as [C O D P K].
  pose proof (WbBase.nonzero d st C D 843%nat 479%nat 207940 100712 addr
    ltac:(vm_compute;reflexivity) (proj1 A) U) as NA.
  pose proof (WbBase.flip d st C D 832%nat 478%nat 207939 100663 t ltac:(vm_compute;reflexivity) V) as NT.
  pose proof (PhysicalGuard.and_pin d st C D 207943 207939 207940 843%nat 546%nat _ _
    ltac:(vm_compute;reflexivity) NT NA) as W.
  change (PhysicalGuard.read d st 207943 (WB.writes (negb t) addr)) in W.
  rewrite WB.writes_iff,E in W. exact W.
Qed.

Lemma selected_value start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> GprAddr.rd st (FetchLine.instruction prev i) <> 0 ->
  UValue.write st (FetchLine.instruction prev i) (prior prev i pc pc_in) =
    Some (ResultPath.result_value st (ResultPath.chosen st)).
Proof.
  intros L st prev i A N. unfold GprAddr.rd in N.
  destruct (ResultRd.trapped st) eqn:T;[exfalso;apply N;reflexivity|].
  destruct (LoadDecode.accepted st) eqn:E;[|exfalso;apply N;reflexivity].
  unfold ResultRd.trapped in T. apply orb_false_iff in T as [I S].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (Slots.on_trace _ _ _ _ L) as [B G].
  pose proof (G _ pc_checked) as P. unfold Bus.selected in P.
  rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff) in P.
  change (DutTrace.signal st 104617 32 (prior prev i pc pc_in)) in P.
  assert (Q : holds d st 104617 32 (prior prev i pc pc_in)).
  { exact (conj (proj1 P) (read_at _ _ H 104617 32 105 115 _ ltac:(vm_compute;auto) P)). }
  pose proof (UValue.value_on_bus d st H _ Q A E
    (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) I)
    (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) S)) as F.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  pose proof (FetchLine.previous _ _ _ _ i L B) as X. fold st prev in X. rewrite X in Y.
  cbv zeta in F. rewrite (RdLookup.chosen d st H A E),<- Y,<- F.
  rewrite <- Y in N. destruct (RdLookup.source st (word st 209152));[reflexivity|exfalso;apply N;reflexivity].
Qed.

Lemma data_pin start env snapshots j i y :
  DutTrace.legal start env snapshots (S j) ->
  DutTrace.signal (env j) reset_n_id 1 1 ->
  i = Slots.slot (env (S j)) ->
  ArbHistory.produces snapshots j i y ->
  DutTrace.signal (fst (snapshots (S j))) 104791 32 y.
Proof.
  intros L R -> P.
  rewrite (ArbHistory.equivalent _ _ _ _ _ _ L),(ArbWriter.equivalent _ _ _ _ _ _ L),
    (PrfWriter.exact_value _ _ _ _ _ _ L) in P.
  destruct (Slots.on_trace _ _ _ _ L) as [B G].
  pose proof (G _ rd_data_checked) as W. unfold Bus.selected in W.
  rewrite (Prf.on_trace _ _ _ _ _ L R B),P in W. exact W.
Qed.

Lemma nonzero t a : WB.destination (negb t) a <> 0 -> a <> 0.
Proof. destruct t;[intros H;exfalso;apply H;reflexivity|auto]. Qed.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (69<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> needs snapshots j i) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i N K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  2: { apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
       apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
       change (n<71)%nat. lia. }
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  destruct (ResultPath.on_trace _ _ _ _ L) as [B [y [Y V]]].
  pose proof (GprAddr.decode _ _ _ _ L A) as F. fold st prev i in F.
  destruct (Z.eq_dec (GprAddr.rd st (FetchLine.instruction prev i)) 0) as [Z0|NZ].
  - pose proof (proj2 (ResultRd.decode _ _ _ _ L A)) as T.
    refine (NoWriteTrace.gates d st H (disabled d st _ _ H B T _) n ltac:(lia)).
    exact (eq_trans F Z0).
  - assert (R:ResultPath.destination st (ResultPath.chosen st) <> 0).
    { apply (nonzero (ResultRd.trapped st)). intro Z0. apply NZ. exact (eq_trans (eq_sym F) Z0). }
    refine (compare d st _ y H R B Y (RefBank.on_trace _ _ _ _ _ _ L B Y R) _ n N).
    refine (data_pin _ _ _ _ i _ L (proj1 (proj2 E)) eq_refl (K E NZ _ _)).
    rewrite (V R). exact (selected_value _ _ _ _ L A NZ).
Qed.

(* Independent obligations for the two control comparisons and the shared
   data history. Only the reference-selected nonzero write needs a value. *)
Definition separate (snapshots:nat->IFF) j i :=
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  GprAddr.needs prev st i 67%nat /\ GprAddr.needs prev st i 68%nat /\
  needs snapshots j i.
Theorem writeback start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  separate snapshots j (Slots.slot (env (S j))) ->
  forall n, (67<=n<=70)%nat -> PhysicalEvent.passes (fst (snapshots (S j))) n.
Proof.
  intros L [W [A D]] n N. destruct (le_dec n 68) as [B|B].
  - refine (GprAddr.on_trace _ _ _ _ L n ltac:(lia) _). intro E.
    assert (n=67%nat \/ n=68%nat) as [-> | ->] by lia;assumption.
  - exact (on_trace _ _ _ _ n L ltac:(lia) (fun _ => D)).
Qed.
End GprData.
