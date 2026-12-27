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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
Module PipelineZicsrRead.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Hypothesis Acc:LoadDecode.accepted st=true.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Lemma source:x=Sequential.fetch env s j i.
Proof. exact (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). Qed.
Lemma decoded:RobFlags.kind old i=7.
Proof.
 refine (PipelineSeipRegister.decoded _ _ _ _ L E N T _ _);fold i;rewrite <-source;assumption.
Qed.
Lemma single:i=O /\ RobFlags.kind old O=7 /\ RobSpan.count old=S i.
Proof.
 destruct (CsrPathHead.event _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E decoded) as (B&_&C).
 pose proof decoded as Ty. rewrite B in Ty. rewrite B. auto.
Qed.
Lemma pin:CsrPathExact.required env s j i <-> Seip.stable (env j) old.
Proof.
 unfold old. rewrite (CsrPathExact.previous_iff _ _ _ _ L E).
 unfold CsrPathExact.required. split;[intro R;exact (R (proj2 (proj2 single)))|auto].
Qed.
Lemma noreturn:Sequential.fetch env s j i<>0x30200073 /\ Sequential.fetch env s j i<>0x10200073.
Proof.
 pose proof (proj1 (CsrPathRequest.code _) K) as C. rewrite source in C.
 split;intro F;rewrite F in C;vm_compute in C;intuition discriminate.
Qed.
Hypothesis W:CsrPathRequest.write x=false.
Hypothesis U:~PipelineSeipSurvivor.outstanding s j.
Lemma quiet:PipelineSeipPassive.quiet env s j i.
Proof.
 split.
 - intro. right. destruct (flag (fst (s j)) 235497) eqn:F;[|reflexivity].
   exfalso. exact (U (proj1 (PipelineSeipSurvivor.live _ _ _ _ (DutEdge.previous _ _ _ _ L)
      (CsrPathCommit.positive _ _ _ _ L E)) F)).
 - intro. rewrite <-source. exact (PipelineSeipOff.nonwrite _ W).
Qed.
Theorem bank n:(26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> Seip.stable (env j) old)).
Proof.
 intro B. rewrite <-pin. exact (PipelinePassiveBank.bank _ _ _ _ L E T Arb Acc
   (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) noreturn (or_introl (proj1 (proj2 single))) quiet n B).
Qed.
Theorem all :
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> Seip.stable (env j) old).
Proof.
 split.
 - intro X. exact (proj1 (bank 37%nat ltac:(lia)) (X 37%nat ltac:(lia)) (or_introl eq_refl)).
 - intros P n B. exact (proj2 (bank n B) (fun _=>P)).
Qed.
End Trace.
End PipelineZicsrRead.
