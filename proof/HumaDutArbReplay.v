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
From Huma Require Import HumaDutArbIssue HumaDutArbHistory HumaDutArbResults HumaDutArbExec
  HumaDutGprData HumaDutGprAddr HumaDutUValue HumaDutCapture HumaDutCapture0
  HumaDutPriority HumaDutCsrEvent HumaDutFetchLine.
Module ArbReplay.
Import ArbResults.
Local Opaque results.
(* The execution outputs sampled at k reach the write ports at k+1.
   A later reset takes priority. Simultaneous results are bitwise ORed. *)
Definition advance st after a prior :=
  if flag after PhysicalGuard.running then
    match results st a with
    | [] => prior
    | v::tl => Z.lor v (fold_right Z.lor 0 tl)
    end
  else 0.
Fixpoint replay (snapshots:nat->IFF) a j :=
  match j with
  | O => 0
  | S k => advance (fst (snapshots k)) (fst (snapshots j)) a (replay snapshots a k)
  end.
Definition read snapshots j i :=
  let a := Prf.preg (fst (snapshots j)) i in
  if a =? 0 then 0 else replay snapshots a j.
Lemma latest start env snapshots j a y :
  DutTrace.legal start env snapshots j ->
  (ArbHistory.last snapshots a j y <-> replay snapshots a j = y).
Proof.
  intro L. induction j as [|j IH].
  - split.
    + intros (k & B & W & _). assert (k=O) as -> by lia.
      change (Some 0 = Some y) in W. now injection W.
    + intro E. exists O. split;[lia|]. split;[now rewrite <- E|intros;lia].
  - pose proof (DutEdge.previous _ _ _ _ L) as P.
    destruct (Frame.at_edge _ _ _ _ P) as [d H].
    rewrite ArbHistory.last_succ,(IH P). cbn [ArbHistory.event replay].
    assert (R:ArbIssue.issue (fst (snapshots j)) a =
      ArbIssue.union (results (fst (snapshots j)) a)).
    { unfold ArbIssue.issue. now rewrite (bus d _ a _ _ H ArbExec.routes_checked). }
    rewrite R. unfold advance.
    destruct (flag _ _);[destruct (results _ _) as [|v vs]|];
      cbn [ArbIssue.union fold_right]; intuition congruence.
Qed.
Theorem exact_value start env snapshots j i y :
  DutTrace.legal start env snapshots j ->
  (ArbHistory.produces snapshots j i y <-> read snapshots j i = y).
Proof.
  intro L. unfold ArbHistory.produces,read. destruct (Prf.preg _ _ =? 0);[reflexivity|].
  exact (latest _ _ _ _ _ _ L).
Qed.
Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in let x := FetchLine.instruction prev i in
  (69<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i ->
   GprAddr.rd st x <> 0 -> forall y,
   UValue.write st x (Capture.prior prev i pc pc_in) = Some y ->
   read snapshots j i = y) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i x N K. refine (GprData.on_trace _ _ _ _ n L N _).
  intros E R y Y. apply (proj2 (exact_value _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L))).
  exact (K E R y Y).
Qed.

End ArbReplay.
