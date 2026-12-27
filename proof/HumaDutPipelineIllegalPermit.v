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
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathDenied
 HumaDutPipelineFetchReport HumaDutModeTrace HumaDutFaultFetch HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutPipelineZicsrTop.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineTrapFence HumaDutFenceNextFetch
 HumaDutFenceNextDenied HumaDutPipelineZicsrPermit HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineWfiGate HumaDutPipelineWfiEvent HumaDutFaultGate.

From Huma Require Import HumaDutPipelineSfencePermit HumaDutPipelineReturnPermit
 HumaDutPipelineWfiPermit HumaDutPipelineWfiSystem HumaDutPipelineSystemDebug
 HumaDutModeNextLegal HumaDutFenceNextDecode HumaDutReadRoute.
Module PipelineIllegalPermit.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis V:LoadDecode.accepted st=true.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let X:word st 209152=x:=PipelineZicsrPermit.instruction _ _ _ _ L E N V.
Lemma csr (K:CsrPathRequest.candidate x=true):flag st 224016=false <-> PipelineZicsrPermit.access old x.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof X as R.
 assert (B:CsrPathField.kind (word st 209152)) by (rewrite R;exact (proj1 (CsrPathRequest.code _) K)).
 destruct (PipelineCsrEcall.clear _ _ H B) as (_&_&_&_&G).
 destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
 unfold st in M,Q,R |- *. rewrite (PipelineZicsrGate.gate _ _ H A V B G),(CsrPathField.address _ _ H B A V),M,Q,R. reflexivity.
Qed.
Lemma sfence (K:FenceFetch.sf_key x=0x12000073):flag st 224016=false <-> PipelineSfencePermit.access old.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
 fold st in H. rewrite <-X in K. unfold PipelineSfencePermit.access. rewrite <-M,<-Q.
 split.
 - intro F. destruct (FenceFetch.permitted _ _) eqn:G;[reflexivity|].
   rewrite (ReadRoute.bit_value _ _ _ _ (FenceDenied.denied _ _ H K G)) in F. discriminate.
 - intro G. rewrite <-(FenceFetch.tvm d st H) in G.
   destruct (PipelineTrapFence.system d st H K G) as (_&_&_&_&Z).
   pose proof (tap_bit _ _ H 224016 824 15 ltac:(vm_compute;auto)) as Y.
   pose proof (tap_bit _ _ H 216371 436 942 ltac:(vm_compute;auto)) as D.
   pose proof V as J.
  unfold LoadDecode.accepted in J. apply andb_true_iff in J as [I EE]. apply negb_true_iff in I.
  pose proof (FenceDecode.step d st H) as P. rewrite EE in P.
  pose proof (FenceDecode.skip d st H) as U. rewrite I in U.
  assert (QA : PhysicalGuard.read d st 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) P Y) as D1.
  pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) D D1) as D2.
  pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) QA D2) as D3.
  pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) U D3) as D4.

   pose proof (ReadRoute.bit_value _ _ _ _ D4) as P0.
   assert (F:flag st 224069=false) by (unfold flag;rewrite Z;reflexivity).
   rewrite F in P0. destruct (flag st 216371),(flag st 224016);first [discriminate P0|reflexivity].
Qed.
Lemma wfi (K:x=0x10500073):flag st 224016=false <-> PipelineWfiPermit.access old.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
 fold st in H. rewrite <-X in K. destruct (PipelineWfiSystem.system _ _ H K) as (_&_&_&_&_&Y).
 rewrite (ReadRoute.bit_value _ _ _ _ Y),M,Q. reflexivity.
Qed.
Lemma returns (K:x=0x30200073 \/ x=0x10200073):flag st 224016=false <-> PipelineReturnPermit.access old x.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineReturnPermit.instruction _ _ _ _ L E N K V) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ (ModeNextLegal.qualifiers d st H _ R)).
 exact (PipelineReturnPermit.privilege _ _ _ _ L).
Qed.
Lemma dret (K:x=2065694835):flag st 224016=false <-> False.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite <-X in K. split;[intro F;exact (PipelineSystemDebug.debug _ _ H F K)|contradiction].
Qed.
End Step.
End PipelineIllegalPermit.
