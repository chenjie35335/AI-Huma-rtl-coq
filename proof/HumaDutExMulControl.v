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
From Huma Require Import HumaDutExMulGpr HumaDutExMulRetire HumaDutExMulLookup HumaDutGprAddr
  HumaDutGprData HumaDutFetchLine HumaDutCsrEvent HumaDutLoadDecode HumaDutResultRd
  HumaDutRobFlags HumaDutRobMask HumaDutCsrIrq HumaDutWb HumaDutStatusBits.
From Huma Require HumaMul.
Module ExMulControl.
Definition normal st := negb (ResultRd.trapped st) && LoadDecode.accepted st.
Definition enabled prev i :=
  RobFlags.on prev i 85 && negb (RobFlags.exceptions prev i) &&
  negb (CsrIrq.taken prev) && negb (RobFlags.on prev i 86).
Definition consistent prev st i :=
  enabled prev i = normal st /\
  (normal st = true -> Dest.dest prev i = bitSlice (FetchLine.instruction prev i) 7 12).
Lemma rd st x c : ExMulLookup.encoding x c ->
  GprAddr.rd st x = if normal st then bitSlice x 7 12 else 0.
Proof.
  intro E. unfold GprAddr.rd,normal. rewrite (ExMulLookup.lookup st _ _ E).
  destruct (ResultRd.trapped st),(LoadDecode.accepted st);reflexivity.
Qed.
Lemma controls prev st i n c :
  ExMulLookup.encoding (FetchLine.instruction prev i) c -> consistent prev st i ->
  GprAddr.needs prev st i n.
Proof.
  intros F [C D]. unfold GprAddr.needs. rewrite (rd st _ _ F).
  unfold WB.writes,RobMask.writes. fold (enabled prev i). rewrite C.
  destruct (normal st) eqn:N.
  - specialize (D eq_refl). rewrite D.
    pose proof (HumaDutExMulResult.ExMulResult.range_field (FetchLine.instruction prev i) 7 5
      ltac:(lia) ltac:(lia)) as T.
    change (0<=bitSlice (FetchLine.instruction prev i) 7 12<32) in T.
    rewrite (Z.mod_small _ _ T),(proj2 (Z.ltb_lt _ _) (proj2 T)).
    destruct (Nat.eqb n 67);[destruct (_ =? 0);reflexivity|auto].
  - destruct (Nat.eqb n 67);[reflexivity|contradiction].
Qed.
Theorem address start env snapshots k c n :
  DutTrace.legal start env snapshots (S k) ->
  let st:=fst (snapshots (S k)) in let prev:=fst (snapshots k) in let i:=Slots.slot (env (S k)) in
  ExMulLookup.encoding (FetchLine.instruction prev i) c -> consistent prev st i ->
  (67<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i F C N. apply (GprAddr.on_trace _ _ _ _ L n N).
  intro. exact (controls _ _ _ _ c F C).
Qed.
(* Traps and writes to x0 need no assumptions about multiplier history. *)
Theorem suppressed start env snapshots k c n :
  DutTrace.legal start env snapshots (S k) ->
  let st:=fst (snapshots (S k)) in let prev:=fst (snapshots k) in let i:=Slots.slot (env (S k)) in
  ExMulLookup.encoding (FetchLine.instruction prev i) c -> consistent prev st i ->
  (normal st = false \/ bitSlice (FetchLine.instruction prev i) 7 12 = 0) ->
  (67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i F C Q N.
  destruct (le_dec n 68) as [B|B];[exact (address _ _ _ _ c n L F C ltac:(lia))|].
  apply (GprData.on_trace _ _ _ _ n L ltac:(lia)). intro. unfold GprData.needs.
  fold i prev st. rewrite (rd st _ _ F).
  destruct Q as [->| ->];[contradiction|destruct (normal st);contradiction].
Qed.
Theorem writeback start env snapshots j k tag c x y n :
  DutTrace.legal start env snapshots (S k) ->
  let st:=fst (snapshots (S k)) in let prev:=fst (snapshots k) in let i:=Slots.slot (env (S k)) in
  ExMulLookup.encoding (FetchLine.instruction prev i) c -> consistent prev st i ->
  ExMulRetire.retained env snapshots j k tag ->
  Arb.write (fst (snapshots j)) tag = Some (HumaMul.expected c x y) ->
  ExMulGpr.operands st x y ->
  (67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
  intros L st prev i F C T W O N.
  destruct (le_dec n 68) as [B|B];[exact (address _ _ _ _ c n L F C ltac:(lia))|].
  exact (ExMulGpr.compare _ _ _ _ _ _ c x y n L T W F O ltac:(lia)).
Qed.
End ExMulControl.
