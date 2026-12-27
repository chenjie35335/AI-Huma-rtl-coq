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
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
Module PipelineFenceBank.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis K:FenceSlot.barrier (RobFlags.kind old i).
Lemma head : FenceSlot.barrier (RobFlags.kind old O).
Proof. rewrite <-(FenceSlot.at_head _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E K). exact K. Qed.
Lemma single : RobSpan.count old=S i.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj2 (RobSpan.spec _ _ H)) as B. fold old in B.
 pose proof (proj1 (B i) (proj2 (proj2 E))) as A.
 assert (Z:~(1<RobSpan.count old)%nat).
 { intro U. pose proof (proj2 (B 1%nat) U) as Y.
   unfold EdgeRetire.rob_valid in Y. rewrite (RobGrant.single_mask d old H) in Y.
   destruct (_ || _) eqn:X;[discriminate|].
   pose proof (FenceControl.group_off d old H head) as W.
   unfold word in Y. rewrite (WbBase.observed_pin _ _ _ _ _ W) in Y. discriminate. }
 lia.
Qed.
Lemma pin : CsrPathExact.required env s j i <-> Seip.stable (env j) old.
Proof.
 unfold old. rewrite (CsrPathExact.previous_iff _ _ _ _ L E).
 unfold CsrPathExact.required. split;[intro R;exact (R single)|auto].
Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis Acc:LoadDecode.accepted st=true.
Hypothesis Op:GprOriginMatch.insn (GprOrigin.source s j i) mod 128=15.
Theorem bank n:(26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> Seip.stable (env j) old)).
Proof.
 intro B. destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M R].
 rewrite <-pin. refine (PipelineFenceCsr.bank _ _ _ _ L E T Arb Acc M _ head n B).
 rewrite <-R. exact Op.
Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> Seip.stable (env j) old).
Proof.
 split.
 - intro A. exact (proj1 (bank 37%nat ltac:(lia)) (A 37%nat ltac:(lia)) (or_introl eq_refl)).
 - intros P n B. exact (proj2 (bank n B) (fun _=>P)).
Qed.
End Trace.
End PipelineFenceBank.
