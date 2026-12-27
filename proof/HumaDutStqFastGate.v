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
Module StqFastGate.
Definition feed n := nth n live_producers (Producer None (Tap 0 1 None 0 0) None).
Definition drives_at n signal ready arg :=
  v (feed n) = Some (StqDataPath.full signal 1) /\ atwidth ready 1 /\ proper 1 arg /\
  ReadZero.drives signal 1 (la (op ready) (tap_expr 1 arg)).
Lemma granted d st n signal ready arg tag :
  observed d st -> drives_at n signal ready arg ->
  StqDataMerge.hit st tag (feed n) = true -> flag st (ReadZero.id ready) = true.
Proof.
  intros H [A [B [C D]]] K. unfold StqDataMerge.hit in K. rewrite A in K.
  apply andb_true_iff in K as [K _]. change (flag st (ReadZero.id signal)=true) in K.
  destruct (good_tap _ _ H 1 arg ltac:(lia) C) as [X Y].
  destruct (bool1 _ X) as [b E]. rewrite E in Y.
  pose proof (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ B) Y) as L.
  rewrite (ReadRoute.bit_value _ _ _ _ L) in K. now apply andb_true_iff in K as [K _].
Qed.
Lemma grant16 d st tag : observed d st -> StqDataMerge.hit st tag (feed 16) = true -> flag st 52919 = true.
Proof.
  intro H. exact (granted _ _ 16 (L 34863 296 952) (L 52919 296 102) (Tap 236270 1 None 849 298)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant17 d st tag : observed d st -> StqDataMerge.hit st tag (feed 17) = true -> flag st 52898 = true.
Proof.
  intro H. exact (granted _ _ 17 (L 34862 296 948) (L 52898 296 101) (Tap 236879 1 None 849 907)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant18 d st tag : observed d st -> StqDataMerge.hit st tag (feed 18) = true -> flag st 52877 = true.
Proof.
  intro H. exact (granted _ _ 18 (L 34860 296 946) (L 52877 296 100) (Tap 236850 1 None 849 878)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant19 d st tag : observed d st -> StqDataMerge.hit st tag (feed 19) = true -> flag st 56890 = true.
Proof.
  intro H. exact (granted _ _ 19 (L 34859 322 701) (L 56890 315 304) (Tap 236919 1 None 849 947)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant20 d st tag : observed d st -> StqDataMerge.hit st tag (feed 20) = true -> flag st 52840 = true.
Proof.
  intro H. exact (granted _ _ 20 (L 34858 296 943) (L 52840 296 98) (Tap 236792 1 None 849 820)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant21 d st tag : observed d st -> StqDataMerge.hit st tag (feed 21) = true -> flag st 56756 = true.
Proof.
  intro H. exact (granted _ _ 21 (L 34857 343 3) (L 56756 339 154) (Tap 56752 79 (Some 32) 333 392)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant22 d st tag : observed d st -> StqDataMerge.hit st tag (feed 22) = true -> flag st 52804 = true.
Proof.
  intro H. exact (granted _ _ 22 (L 34856 296 940) (L 52804 296 96) (Tap 236734 1 None 849 762)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant23 d st tag : observed d st -> StqDataMerge.hit st tag (feed 23) = true -> flag st 56811 = true.
Proof.
  intro H. exact (granted _ _ 23 (L 34855 322 697) (L 56811 315 301) (Tap 236906 1 None 849 934)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant24 d st tag : observed d st -> StqDataMerge.hit st tag (feed 24) = true -> flag st 52768 = true.
Proof.
  intro H. exact (granted _ _ 24 (L 34853 296 934) (L 52768 296 94) (Tap 236676 1 None 849 704)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant25 d st tag : observed d st -> StqDataMerge.hit st tag (feed 25) = true -> flag st 52753 = true.
Proof.
  intro H. exact (granted _ _ 25 (L 34852 296 932) (L 52753 296 93) (Tap 236560 1 None 849 588)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
Lemma grant26 d st tag : observed d st -> StqDataMerge.hit st tag (feed 26) = true -> flag st 56672 = true.
Proof.
  intro H. exact (granted _ _ 26 (L 34851 343 0) (L 56672 339 143) (Tap 56669 79 (Some 32) 333 390)
    tag H ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End StqFastGate.
