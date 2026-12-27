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
Module StqDataVersion.
Lemma gates h r : (h<7)%nat -> 0<r<32 -> exists g, StqDataGate.valid h r g.
Proof.
  intros H A.
  destruct h as [|h]; [eexists;exact (StqDataGate0.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate1.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate2.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate3.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate4.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate5.checked _ A)|].
  destruct h as [|h]; [eexists;exact (StqDataGate6.checked _ A)|]. lia.
Qed.
(* A version is an edge and physical tag. The old architectural map uses
   the PRF before edge j. Earlier slots use the PRF after edge j. *)
Fixpoint version prev (j i:nat) r : nat * Z :=
  match i with
  | O => (Nat.pred j, StqDataArch.tag_at prev r)
  | S h => if StqDataFold.hit prev h r then (j,Prf.preg prev h)
           else version prev j h r
  end.
Definition fetch snaps (v:nat * Z) :=
  if snd v =? 0 then 0 else ArbReplay.replay snaps (snd v) (fst v).
Definition rs2 prev j i x :=
  let r:=bitSlice x 20 25 in if r =? 0 then (j,0) else version prev j i r.
Lemma bounded prev j i r : (fst (version prev j i r) <= j)%nat.
Proof.
  induction i as [|h IH];cbn [version fst];[lia|].
  destruct (StqDataFold.hit prev h r);[apply Nat.le_refl|exact IH].
Qed.
Lemma at_slot start env snapshots j i r :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  (i<8)%nat -> 0<r<32 ->
  ReadLanes.bank_read (fst (snapshots (S j))) i r =
  fetch snapshots (version (fst (snapshots j)) j i r).
Proof.
  intros L R I A. induction i as [|h IH].
  - destruct (StqDataBefore.capture _ _ _ _ _ L R A) as [B E].
    rewrite E. cbn [version]. unfold fetch,PrfBank.architectural. cbn [fst snd].
    destruct (StqDataArch.tag_at _ _ =? 0) eqn:Z; [reflexivity|].
    apply Z.eqb_neq in Z. destruct j as [|j].
    + destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ N] & _).
      destruct R as [_ P]. congruence.
    + apply (StqDataProducer.history _ _ _ _ _ (DutEdge.previous _ _ _ _ L)). lia.
  - destruct (gates h r ltac:(lia) A) as [g G].
    rewrite (StqDataFold.step _ _ _ _ h r g L R ltac:(lia) A G).
    cbn [version]. destruct (StqDataFold.hit _ _ _);[|apply IH;lia].
    exact (StqDataTag.commit _ _ _ _ h L R ltac:(lia)).
Qed.
Theorem operand start env snapshots j i x :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  (i<8)%nat ->
  MemStep.operand (fst (snapshots (S j))) i x =
  fetch snapshots (rs2 (fst (snapshots j)) j i x).
Proof.
  intros L R I. unfold MemStep.operand,rs2.
  destruct (bitSlice x 20 25 =? 0) eqn:Z;[reflexivity|].
  apply Z.eqb_neq in Z. apply (at_slot _ _ _ _ _ _ L R I).
  assert (0<=bitSlice x 20 25<32).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. } lia.
Qed.
End StqDataVersion.
