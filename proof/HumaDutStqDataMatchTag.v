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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutStqDataTag HumaDutStqDataArch HumaDutStqDataBefore
  HumaDutStqDataGate HumaDutStqDataFold HumaDutReadLanes HumaDutMemStep
  HumaDutStqDataGate0 HumaDutStqDataGate1 HumaDutStqDataGate2 HumaDutStqDataGate3
  HumaDutStqDataGate4 HumaDutStqDataGate5 HumaDutStqDataGate6.
From Huma Require Import HumaDutStqDataVersion HumaDutStqDataReg HumaDutStqDataHistory.
Module StqDataMatchTag.
Import StqDataVersion StqDataTag.
Definition same_tag snapshots k a v :=
  a = snd v /\ a <> 0 /\ stable snapshots a k (fst v).
Definition coherent (snapshots:nat -> IFF) k s w v :=
  let st:=fst (snapshots k) in let a:=StqDataPrf.tagno st (rf s) in
  if omit st s then snd v = 0
  else if fast st a then
    (late st a = true -> same_tag snapshots k a v) /\
    Forall (StqDataWitness.matches st a w (fetch snapshots v)) live_producers
  else same_tag snapshots k a v.
Lemma replay start env snapshots k a v :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (fst v) ->
  same_tag snapshots k a v -> ArbReplay.replay snapshots a k = fetch snapshots v.
Proof.
  intros L T [E [A V]]. unfold fetch. rewrite <- E, (proj2 (Z.eqb_neq a 0) A).
  exact (same _ _ _ _ _ _ L T V).
Qed.
Theorem issue start env snapshots k s w v :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (fst v) ->
  0 <= w -> coherent snapshots k s w v ->
  StqDataProducer.result snapshots k s mod 2^w = fetch snapshots v mod 2^w.
Proof.
  intros L T W C. unfold coherent in C. unfold StqDataProducer.result.
  set (st:=fst (snapshots k)) in *. set (a:=StqDataPrf.tagno st (rf s)) in *.
  destruct (omit st s) eqn:O.
  - unfold fetch. rewrite C. reflexivity.
  - destruct (fast st a) eqn:F.
    + apply (StqDataWitness.combine _ _ _ _ _ W). split;[|exact (proj2 C)].
      intros [H|H];[change (fast st a = false) in H;congruence|]. now rewrite (replay _ _ _ _ _ _ L T (proj1 C H)).
    + unfold StqDataProducer.from_sources. now rewrite F,(replay _ _ _ _ _ _ L T C).
Qed.
(* For ordinary stores, find the active issue which fed the selected
   STD lane. A held execute latch may span arbitrarily many cycles. *)
Import StqDataHistory StqDataSource StqDataStage StqDataSelect StqDataIssue.
Fixpoint issued (env:nat -> State) (snapshots:nat -> IFF) k s w v :=
  match k with
  | O => False
  | S j => LoadLogic.flag (env j) 2 = true /\
      if flag_of (fst (snapshots j)) (advance (lane s))
      then coherent snapshots j s w v
      else issued env snapshots j s w v
  end.
Fixpoint writer env (snapshots:nat -> IFF) k q w v :=
  match k with
  | O => False
  | S j => let st:=fst (snapshots j) in
    flag_of st (alloc (port_at q)) = false /\
    match selected_port st q with
    | Some s => flag_of st (rmw (tag (lane s))) = false /\ issued env snapshots j s w v
    | None => writer env snapshots j q w v
    end
  end.
Lemma held start env snapshots k s w v :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (fst v) ->
  0<=w -> issued env snapshots k s w v ->
  StqDataResolve.reads env snapshots k s w (fetch snapshots v).
Proof.
  intros L T W. induction k as [|j IH];[contradiction|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [issued StqDataResolve.reads]. intros [R K]. rewrite R.
  destruct (flag_of _ _);[exact (StqDataMatchTag.issue _ _ _ _ _ _ _ P T W K)|exact (IH P K)].
Qed.
Lemma history start env snapshots k q w v :
  DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (fst v) ->
  0<=w -> writer env snapshots k q w v ->
  StqDataResolve.agrees env snapshots k q w (fetch snapshots v).
Proof.
  intros L T W. induction k as [|j IH];[contradiction|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [writer StqDataResolve.agrees]. intros [A K]. rewrite A.
  destruct (selected_port _ _) as [s|];[|exact (IH P K)].
  destruct K as [N H]. unfold StqDataResolve.sample. rewrite N.
  exact (held _ _ _ _ _ _ _ P T W H).
Qed.
Theorem store start env snapshots j i q w x :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  (i<8)%nat -> 0<=w ->
  writer env snapshots j q w (rs2 (fst (snapshots j)) j i x) ->
  StqDataResolve.agrees env snapshots j q w
    (MemStep.operand (fst (snapshots (S j))) i x).
Proof.
  intros L R I W H. rewrite (StqDataVersion.operand _ _ _ _ _ _ L R I).
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  refine (history _ _ _ _ _ _ _ P _ W H). apply (prefix _ _ _ _ _ P).
  unfold rs2. destruct (bitSlice _ _ _ =? 0);[apply Nat.le_refl|apply bounded].
Qed.
End StqDataMatchTag.
