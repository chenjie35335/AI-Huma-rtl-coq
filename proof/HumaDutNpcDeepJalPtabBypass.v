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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
From Huma Require Import HumaDutNpcDeepJalPtabRead HumaDutNpcDeepJalPtabGroup HumaDutNpcDeepJalFifoBase.
Module NpcDeepJalPtabBypass.
Import NpcDeepJalPtabRead NpcDeepJalPtabGroup.
Lemma circuit :
 row_at cells 310 114=Some (assignment 172939 846
  (VExprCond (node 172932) (expr group) (node 172938))).
Proof. vm_compute;reflexivity. Qed.
Lemma read_pc d st : observed d st -> routed d st ->
 0<=head st<16 /\ NpcDeepJalFifoBase.fetch st=
  if PtabCount.size st=?0 then word st 262235 else StqWrite.cut (item st (head st)) 206 32.
Proof.
 intros H U. destruct (NpcDeepJalPtabRead.read _ _ H U) as [Q T]. split;[exact Q|].
 pose proof (ArbBus.evaluate d st _ H group_valid) as G. rewrite size_group in G.
 pose proof (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ circuit ltac:(lia)
   (PtabCount.empty _ _ H) G (PhysicalPc.get d st H 172938 846 106 166 ltac:(vm_compute;auto)))) as M.
 unfold result_word in T. unfold NpcDeepJalFifoBase.fetch. rewrite M,T. destruct (PtabCount.size st=?0).
 - exact (field_pc _ _ H).
 - reflexivity.
Qed.
End NpcDeepJalPtabBypass.
