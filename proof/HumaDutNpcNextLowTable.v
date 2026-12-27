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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
From Huma Require Import HumaDutNpcNextOther
  HumaDutNpcNextLow0 HumaDutNpcNextLow1 HumaDutNpcNextLow2 HumaDutNpcNextLow3 HumaDutNpcNextLow4 HumaDutNpcNextLow5 HumaDutNpcNextLow6 HumaDutNpcNextLow7.
Module NpcNextLowTable.
Import NpcNextOther.
Definition table := NpcNextLow0.entries ++
  NpcNextLow1.entries ++
  NpcNextLow2.entries ++
  NpcNextLow3.entries ++
  NpcNextLow4.entries ++
  NpcNextLow5.entries ++
  NpcNextLow6.entries ++
  NpcNextLow7.entries.
Lemma checked : Forall2 verified (seq O 128) table.
Proof.
  change (Forall2 verified (seq 0 16 ++ seq 16 16 ++ seq 32 16 ++ seq 48 16 ++ seq 64 16 ++ seq 80 16 ++ seq 96 16 ++ seq 112 16) table).
  unfold table.
  apply Forall2_app;[exact NpcNextLow0.checked|].
  apply Forall2_app;[exact NpcNextLow1.checked|].
  apply Forall2_app;[exact NpcNextLow2.checked|].
  apply Forall2_app;[exact NpcNextLow3.checked|].
  apply Forall2_app;[exact NpcNextLow4.checked|].
  apply Forall2_app;[exact NpcNextLow5.checked|].
  apply Forall2_app;[exact NpcNextLow6.checked|].
  exact NpcNextLow7.checked.
Qed.
Lemma related xs ys : Forall2 verified xs ys -> forall m n,
  nth_error xs m = Some n -> exists r, nth_error ys m = Some r /\ verified n r.
Proof.
  intros V. induction V;intros [|m] n U;try discriminate.
  - injection U as <-. eexists. split;[reflexivity|assumption].
  - exact (IHV m _ U).
Qed.
Lemma lookup n : (n<128)%nat -> exists r, nth_error table n = Some r /\ verified n r.
Proof.
  intro N. apply (related _ _ checked).
  rewrite nth_error_nth' with (d:=O) by (rewrite length_seq;lia). now rewrite seq_nth by lia.
Qed.
End NpcNextLowTable.
