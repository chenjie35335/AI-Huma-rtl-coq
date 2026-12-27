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
From Huma Require Import HumaDutGprData HumaDutCsrAlias.
Module PipelineGprReverse.
Local Opaque RdLookup.lookup UValue.write ResultPath.chosen.
Lemma gate d st addr t :
  observed d st -> PhysicalGuard.active st -> DutTrace.signal st 100712 5 addr ->
  DutTrace.signal st 100663 1 (Z.b2z t) ->
  WB.destination (negb t) addr <> 0 -> DutTrace.signal st 362484 1 1.
Proof.
  intros H [Sel Run] A T E.
  assert (X : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Sel).
  assert (Y : PhysicalGuard.read d st 102855 true) by
    exact (read_at _ _ H 102855 1 50 1 1 ltac:(vm_compute;auto) Run).
  pose proof H as HH.
  pose proof (read_at d st H 100712 5 843 442 _ ltac:(vm_compute;auto) A) as U.
  pose proof (read_at d st H 100663 1 832 344 _ ltac:(vm_compute;auto) T) as V.
  destruct H as [C O D P K].
  pose proof (WbBase.nonzero d st C D 843%nat 479%nat 207940 100712 addr
    ltac:(vm_compute;reflexivity) (proj1 A) U) as NA.
  pose proof (WbBase.flip d st C D 832%nat 478%nat 207939 100663 t ltac:(vm_compute;reflexivity) V) as NT.
  pose proof (PhysicalGuard.and_pin d st C D 207943 207939 207940 843%nat 546%nat _ _
    ltac:(vm_compute;reflexivity) NT NA) as W.
  change (PhysicalGuard.read d st 207943 (WB.writes (negb t) addr)) in W.
  rewrite WB.writes_iff,(proj2 (Z.eqb_neq _ _) E) in W.
  pose proof (PhysicalGuard.and_pin d st C D 103854 104581 207943 843%nat 583%nat true true
    ltac:(vm_compute;reflexivity) X W) as U1.
  pose proof (PhysicalGuard.and_pin d st C D 103884 103854 102855 843%nat 620%nat true true
    ltac:(vm_compute;reflexivity) U1 Y) as U2.
  assert (G:DutTrace.signal st 334307 1 1).
  { apply (PhysicalGuard.field d st _ true).
    apply (compute _ _ HH 334307 1 843 657
      (VExprCond (node 103884) (RV.lit 1 1) (RV.lit 1 0)) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in U2.
    rewrite U2. reflexivity. }
  split;[exact (proj1 G)|].
  rewrite (CsrAlias.driven HH 843%nat 657%nat 334307 138%nat 362484 ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity)). exact (proj2 G).
Qed.

Lemma compare d st y :
  observed d st -> DutTrace.signal st 99998 63 y ->
  DutTrace.signal st 362484 1 1 -> PhysicalEvent.passes st 69 ->
  word st 104791=y mod 2^32.
Proof.
  intros H R G P.
  change (Forall (DutTrace.guarded st) [(362484,362485)]) in P.
  apply Forall_cons_iff in P. destruct (proj1 P G) as [_ F].
  cbn [snd] in F.
  rewrite (CsrAlias.driven H 845%nat 61%nat 103883 139%nat 362485 ltac:(vm_compute;auto)
    ltac:(vm_compute;reflexivity)) in F.
  pose proof (read_at d st H 99998 63 845 28 _ ltac:(vm_compute;auto) R) as Y.
  pose proof (WbBase.low32 d st y (proj1 R) Y) as Low.
  destruct (PhysicalPc.get d st H 104791 32 122 688 ltac:(vm_compute;auto)) as [B V].
  assert (T: row_at cells 845 61=Some (eqn 103883 (test (node 104791) (low 99998 32)))) by
    (vm_compute;reflexivity).
  assert (Z0:sfind 103883 st = one (Z.b2z (word st 104791 =? y mod 2^32))).
  { rewrite <- (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ T))).
    apply (compute _ _ H _ _ _ _ _ _ T).
    unfold ev,test,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in V. rewrite V,Low.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((word st 104791 mod 2^32) =? ((y mod 2^32) mod 2^32))))) =
      one (Z.b2z (word st 104791 =? y mod 2^32))).
    rewrite (Z.mod_small _ _ B),Z.mod_mod by lia. destruct (_ =? _);reflexivity. }
  rewrite Z0 in F. destruct (Z.eqb_spec (word st 104791) (y mod 2^32));[assumption|discriminate F].
Qed.

Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=FetchLine.instruction old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Theorem data : GprAddr.rd st x<>0 -> PhysicalEvent.passes st 69 ->
  word st 104791=ResultPath.result_value st (ResultPath.chosen st).
Proof.
  intros NZ P.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ResultPath.on_trace _ _ _ _ L) as [B [y [Y V]]].
  pose proof (GprAddr.decode _ _ _ _ L A) as F. fold st old i x in F.
  pose proof (proj2 (ResultRd.decode _ _ _ _ L A)) as T.
  assert (D:WB.destination (negb (ResultRd.trapped st)) (ResultPath.destination st (ResultPath.chosen st))<>0).
  { intro Z0. apply NZ. exact (eq_trans (eq_sym F) Z0). }
  transitivity (y mod 2^32);[|exact (V (GprData.nonzero _ _ D))].
  exact (compare _ _ _ H Y (gate _ _ _ _ H A B T D) P).
Qed.

Theorem needs : PhysicalEvent.passes st 69 -> GprData.needs s j i.
Proof.
  intros P NZ y W.
  pose proof (GprData.selected_value _ _ _ _ L A NZ) as G.
  pose proof (eq_trans (eq_sym G) W) as Y. injection Y as <-.
  rewrite (ArbHistory.equivalent _ _ _ _ _ _ L),(ArbWriter.equivalent _ _ _ _ _ _ L),
    (PrfWriter.exact_value _ _ _ _ _ _ L).
  destruct (Slots.on_trace _ _ _ _ L) as [I R].
  pose proof (R _ rd_data_checked) as V. unfold Bus.selected in V.
  rewrite (Prf.on_trace _ _ _ _ _ L (proj1 (proj2 E)) I) in V.
  transitivity (word st 104791);[|exact (data NZ P)].
  change (DutTrace.signal st 104791 32 (Prf.result old st i)) in V.
  unfold word. rewrite (proj2 V). reflexivity.
Qed.

Theorem iff69 : PhysicalEvent.passes st 69 <-> GprData.needs s j i.
Proof.
  split;[exact needs|].
  intro G. exact (GprData.on_trace _ _ _ _ 69 L ltac:(lia) (fun _=>G)).
Qed.
End Trace.
End PipelineGprReverse.
