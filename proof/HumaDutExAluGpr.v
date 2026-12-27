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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
Module ExAluGpr.
Import StatusBits ExMulRetire.
Definition operands st x y := word st 215200=x /\ word st 215215=y.
Lemma inputs start env snapshots j :
  DutTrace.legal start env snapshots j ->
  exists d, observed d (fst (snapshots j)) /\ Bus.routed d (fst (snapshots j)).
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  exists d. split;[exact H|]. intros k p n T. unfold input_at in T.
  destruct (row_at HumaCircuit.inputs p n) as [[h w b addr e]|] eqn:E; [|contradiction].
  destruct addr; [contradiction|]. change (h=k) in T. subst k.
  destruct (B _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (A _ _ _ E) X).
Qed.
Theorem compare start env snapshots j k tag c x y n :
  DutTrace.legal start env snapshots (S k) ->
  let st := fst (snapshots j) in let wb:=fst (snapshots (S j)) in
  let commit := fst (snapshots (S k)) in let i := Slots.slot (env (S k)) in
  retained env snapshots (S j) k tag -> flag wb PhysicalGuard.running=true ->
  ArbProducer.agreeing st tag (ExAlu.result c x y) ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit x y -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L st wb commit i (B & N & T & Q) A W F [X Y] R.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  apply (GprData.on_trace _ _ _ _ n L R). intro E.
  unfold GprData.needs. fold i commit. intros _ z U.
  rewrite (ExAlu.write d commit _ c _ H F),X,Y in U.
  injection U as <-. unfold ArbHistory.produces.
  fold i in T. rewrite T,(proj2 (Z.eqb_neq _ _) N).
  exists (S j). split;[exact B|]. split.
  - cbn [ArbHistory.event]. fold wb st. rewrite A. exact (ArbProducer.produced _ _ _ W).
  - intros m Z. rewrite <- (ArbHistory.observed_event _ _ _ _ _ (earlier _ _ _ _ m L ltac:(lia)) N).
    exact (Q m Z).
Qed.
End ExAluGpr.
