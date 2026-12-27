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
From Huma Require Import HumaDutPipelineTrapOrigin HumaDutPipelineTrapDecode HumaDutPipelineIllegalPermit
 HumaDutPipelineSystemPlain HumaDutPipelineDomain HumaDutPipelineSystemGates HumaDutPipelineFetchReport
 HumaDutPipelineBranch HumaDutNpcDeepVector HumaDutGprPositiveLookup HumaDutStqFastTypeStore.
From Huma Require Import HumaDutNoWrite HumaDutPipelineOperandDecode HumaDutRdDecode HumaDutFaultLegal HumaDutTrapLogic HumaDutPipelineTrapIllegal HumaDutCsrPathLookup.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutPipelineIllegalCauseDecode HumaDutCsrPathTable HumaDutPipelinePrivGap HumaDutPipelineReturnGap HumaDutCsrPathAccess.
Module PipelineIllegalCausePermit.
Import Bus PipelineIllegalCauseDecode.
Definition down hi lo:=map (fun i=>hi-Z.of_nat i) (seq 0 (Z.to_nat (hi-lo+1))).
Definition addresses:=
 [349;771;770;333;384;324;323;322;321;320;288;266;262;261;260;256;794;3202;3200;774;778;3074;3072]++
 down 1855 1827++down 2975 2946++[2944;1879;784]++down 1007 928++down 831 803++
 down 2847 2819++[800;2818;2816;1863;835;836;834;833;832;773;772;769;768]++down 3861 3857.
Lemma table:addresses=map CsrPathTable.addr CsrPathLookup.rows++[3857].
Proof. vm_compute;reflexivity. Qed.
Lemma support a:CsrPathLookup.supported a=true <-> In a addresses.
Proof.
 unfold CsrPathLookup.supported,CsrPathTable.present.
 rewrite table,in_app_iff,orb_true_iff,existsb_exists,in_map_iff,Z.eqb_eq.
 cbn [In]. split;intros [[t [A B]]|B].
 - left. exists t. now rewrite Z.eqb_eq in B.
 - right;now left.
 - left. exists t. rewrite Z.eqb_eq. tauto.
 - right. tauto.
Qed.
Definition register old x:=
 let a:=bitSlice x 20 32 in let m:=word old 235493 in let status:=word old 235490 in
 bitSlice a 8 10<=m /\ (bitSlice a 10 12=3 -> CsrPathRequest.write x=false) /\
 (a=384 -> m=1 -> Z.testbit status 20=false) /\ bitSlice a 4 12<>123 /\ In a addresses.
Lemma csr old x:PipelineZicsrPermit.access old x <-> register old x.
Proof.
 unfold PipelineZicsrPermit.access,register,TrapLogic.mode,CsrPathPermit.deny,CsrPathAccess.limit,CsrPathAccess.ro,CsrPathAccess.debug,CsrPathAccess.virtual.
 rewrite !orb_false_iff,negb_false_iff,support,Z.ltb_ge,!andb_false_iff,!Z.eqb_neq.
 set (a:=bitSlice x 20 32). set (m:=word old 235493).
 destruct (Z.eq_dec (bitSlice a 10 12) 3),(Z.eq_dec a 384),(Z.eq_dec m 1);tauto.
Qed.
Definition enabled old x:=
 (x mod 128<>115 \/ x=115 \/ x=1048691) \/
 (CsrPathRequest.candidate x=true /\ register old x) \/
 (FenceFetch.sf_key x=0x12000073 /\ ~PipelinePrivGap.denied old x) \/
 (PipelineReturnGap.returns x /\ ~PipelineReturnGap.denied old x) \/
 (x=0x10500073 /\ ~PipelinePrivGap.denied old x).
Lemma permitted old x:PipelineTrapIllegal.permitted old x <-> enabled old x.
Proof.
 unfold PipelineTrapIllegal.permitted,enabled,PipelineReturnGap.returns.
 rewrite csr,PipelineReturnGap.permit,PipelinePrivGap.wfi.
 assert (S:FenceFetch.sf_key x=0x12000073 ->
   (PipelineSfencePermit.access old <-> ~PipelinePrivGap.denied old x)) by apply PipelinePrivGap.sf.
 destruct (Z.eq_dec (FenceFetch.sf_key x) 0x12000073) as [A|A];[rewrite (S A)|].
 - destruct (Z.eq_dec x 0x10500073) as [->|X];tauto.
 - destruct (Z.eq_dec x 0x10500073) as [->|X];tauto.
Qed.
Definition valid old x:=encoded x=true /\ enabled old x.
Lemma rejected old x:PipelineTrapIllegal.rejected old x <-> ~valid old x.
Proof. unfold PipelineTrapIllegal.rejected,valid. rewrite decoded,permitted. reflexivity. Qed.
End PipelineIllegalCausePermit.
