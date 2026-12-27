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
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdPlan HumaDutRdLookup.
Module RdStep.
Lemma accepted d st prev (H:observed d st) :
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  CsrIrq.taken prev = false -> CsrIrq.synchronous prev = false ->
  LoadDecode.accepted st = true.
Proof.
  intros A C T S.
  pose proof (LdStep.irq d st H A) as I. rewrite <- (proj1 C),T in I.
  rewrite (proj2 C T) in S.
  pose proof (NpcFetch.normal_fetch d st H A
    (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) I)
    (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) S)) as F.
  unfold LoadDecode.accepted. rewrite I. unfold flag. rewrite F. reflexivity.
Qed.
Definition normal prev st i :=
  match RdLookup.source st (insn prev i) with
  | None => RobMask.writes prev i = false
  | Some v => RobFlags.on prev i 85 = true /\ RobFlags.exceptions prev i = false /\
    RobFlags.on prev i 86 = false /\ Dest.dest prev i = WritePath.field prev i /\
    Prf.result prev st i = ResultPath.payload st v
  end.
Definition contract prev st i :=
  if CsrIrq.taken prev then True else
  if CsrIrq.synchronous prev then RobWrite.breakpoint prev i else
  if skip (insn prev i) then RobMask.writes prev i = false else normal prev st i.
Lemma supplied_when_selected d st v xs (J:incl (map RdPlan.key xs) entries) (H:observed d st) :
  LoadDecode.accepted st = true ->
  RdLookup.lookup st (word st 209152) xs = Some v -> ResultRd.supplied st = true.
Proof.
  intros E V. unfold ResultRd.supplied. rewrite E.
  cbn [andb]. change (existsb (flag st) (map pin entries) = true).
  exact (RdLookup.enabled d st H v xs J V).
Qed.
Local Opaque RdLookup.lookup.
Lemma reduce start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  (CsrIrq.taken prev = false -> PhysicalChecker.matching prev st i) ->
  contract prev st i -> NoWrite.contract prev st i.
Proof.
  intros L st prev i A C M N. unfold contract in N. unfold NoWrite.contract.
  destruct (CsrIrq.taken prev) eqn:T;[exact N|].
  destruct (CsrIrq.synchronous prev) eqn:S;[exact N|].
  destruct (skip (insn prev i)) eqn:K;[exact N|].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (accepted d st prev H A C T S) as E.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as Y. fold st i in Y. rewrite E in Y.
  pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
  fold st prev in X. rewrite X,<- (M eq_refl (or_intror E)) in Y. fold (insn prev i) in Y.
  unfold RobWrite.normal,RobWrite.regno,WritePath.target.
  rewrite (RdLookup.chosen d st H A E),Y.
  unfold normal in N. destruct (RdLookup.source st (insn prev i)) as [v|] eqn:V.
  - assert (U : ResultRd.supplied st = true).
    { rewrite <- Y in V. unfold RdLookup.source in V. exact (supplied_when_selected d st v RdPlan.rows RdLookup.subset H E V). }
    destruct N as (P & Q & R & W & D).
    unfold skip in K. apply orb_false_iff in K as [_ Z0].
    change ((WritePath.field prev i =? 0) = false) in Z0.
    assert (B:0 <= WritePath.field prev i < 32).
    { unfold WritePath.field. rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
    unfold RobMask.writes. rewrite P,Q,T,R,W,Z0,(proj2 (Z.ltb_lt _ _) (proj2 B)),U,(Z.mod_small _ _ B).
    split;[reflexivity|intros;exact D].
  - rewrite N. split;[destruct (ResultRd.supplied st);reflexivity|intro B;exfalso;apply B;reflexivity].
Qed.
End RdStep.
