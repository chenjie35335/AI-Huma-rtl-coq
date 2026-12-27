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
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastMixed HumaDutStqFastWriter HumaDutStqDataHistory HumaDutMemStep.
Module StqFastCombined.
Import StqDataVersion StqDataTag StqFastMixed.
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
  destruct (flag_of _ _);[exact (StqFastMixed.issue _ _ _ _ _ _ _ P T W K)|exact (IH P K)].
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
Lemma original_issue start env snapshots k s w v :
 DutTrace.legal start env snapshots (fst v) -> 0<=w ->
 StqFastWriter.issued env snapshots k s v -> issued env snapshots k s w v.
Proof.
 intros L W. induction k as [|j IH];[contradiction|].
 cbn [issued StqFastWriter.issued]. intros [A T]. split;[exact A|].
 destruct (flag_of _ _);[exact (StqFastMixed.old _ _ _ _ _ _ _ L W T)|exact (IH T)].
Qed.
Theorem original start env snapshots k q w v :
 DutTrace.legal start env snapshots (fst v) -> 0<=w ->
 StqFastWriter.writer env snapshots k q v -> writer env snapshots k q w v.
Proof.
 intros L W. induction k as [|j IH];[contradiction|].
 cbn [writer StqFastWriter.writer]. intros [A T]. split;[exact A|].
 destruct (selected_port _ _);[|exact (IH T)].
 split;[exact (proj1 T)|exact (original_issue _ _ _ _ _ _ _ L W (proj2 T))].
Qed.
End StqFastCombined.
