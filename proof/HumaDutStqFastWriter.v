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
From Huma Require Import HumaDutStqFastHistory HumaDutStqDataHistory HumaDutMemStep.
Module StqFastWriter.
Import StqDataVersion StqDataTag StqFastHistory.
(* Only tag, grant, reset and interval constraints occur here. The data
   identity used by StqDataMatchTag follows from the actual winning packet. *)
Definition coherent (snapshots:nat -> IFF) k s (v:nat*Z) :=
  let st:=fst (snapshots k) in let a:=StqDataPrf.tagno st (rf s) in
  if omit st s then snd v = 0
  else if fast st a then
    late st a = false /\ a = snd v /\ a <> 0 /\
    (k < fst v)%nat /\ active snapshots k (fst v) /\
    forall c, In c live_producers -> StqDataMerge.hit st a c = true ->
      winner snapshots k (fst v) a c
  else StqDataMatchTag.same_tag snapshots k a v.
Lemma issue start env snapshots k s w v :
 DutTrace.legal start env snapshots (fst v) -> coherent snapshots k s v ->
 StqDataMatchTag.coherent snapshots k s w v.
Proof.
 intros L. unfold coherent, StqDataMatchTag.coherent.
 set (st:=fst (snapshots k)). set (a:=StqDataPrf.tagno st (rf s)).
 destruct (omit st s);[trivial|]. destruct (fast st a);[|trivial].
 intros (N & E & NZ & B & R & C). split;[congruence|].
 apply Forall_forall. intros c I G.
 pose proof (StqFastHistory.value _ _ _ _ _ _ _ L B R (C c I G) G) as V.
 unfold fetch. rewrite <- E,(proj2 (Z.eqb_neq a 0) NZ),V. reflexivity.
Qed.
Import StqDataHistory StqDataSource StqDataStage StqDataSelect StqDataIssue.
Fixpoint issued (env:nat -> State) (snapshots:nat -> IFF) k s v :=
  match k with
  | O => False
  | S j => LoadLogic.flag (env j) 2 = true /\
      if flag_of (fst (snapshots j)) (advance (lane s))
      then coherent snapshots j s v
      else issued env snapshots j s v
  end.
Fixpoint writer env (snapshots:nat -> IFF) k q v :=
  match k with
  | O => False
  | S j => let st:=fst (snapshots j) in
    flag_of st (alloc (port_at q)) = false /\
    match selected_port st q with
    | Some s => flag_of st (rmw (tag (lane s))) = false /\ issued env snapshots j s v
    | None => writer env snapshots j q v
    end
  end.
Lemma held start env snapshots k s w v :
 DutTrace.legal start env snapshots (fst v) -> issued env snapshots k s v ->
 StqDataMatchTag.issued env snapshots k s w v.
Proof.
 intros L. induction k as [|j IH];[contradiction|].
 cbn [issued StqDataMatchTag.issued]. intros [A T]. split;[exact A|].
 destruct (flag_of _ _);[exact (StqFastWriter.issue _ _ _ _ _ _ _ L T)|exact (IH T)].
Qed.
Theorem reduce start env snapshots k q w v :
 DutTrace.legal start env snapshots (fst v) -> writer env snapshots k q v ->
 StqDataMatchTag.writer env snapshots k q w v.
Proof.
 intros L. induction k as [|j IH];[contradiction|].
 cbn [writer StqDataMatchTag.writer]. intros [A T]. split;[exact A|].
 destruct (selected_port _ _);[|exact (IH T)].
 split;[exact (proj1 T)|exact (held _ _ _ _ _ _ _ L (proj2 T))].
Qed.
Theorem at_store start env snapshots j i q w x :
 DutTrace.legal start env snapshots j ->
 writer env snapshots j q (rs2 (fst (snapshots j)) j i x) ->
 StqDataMatchTag.writer env snapshots j q w (rs2 (fst (snapshots j)) j i x).
Proof.
 intros L C. refine (reduce start env _ _ _ _ _ _ C). apply (prefix _ _ _ _ _ L).
 unfold rs2. destruct (bitSlice _ _ _ =? 0);[apply Nat.le_refl|apply bounded].
Qed.
End StqFastWriter.
