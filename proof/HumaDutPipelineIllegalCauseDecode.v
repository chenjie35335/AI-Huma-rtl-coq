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
Module PipelineIllegalCauseDecode.
Import NoWrite.
Definition form_eq (a b:form):bool:=
 match a,b with Code,Code|Full,Full|Fence,Fence|Short,Short|Rtype,Rtype=>true|_,_=>false end.
Lemma form_exact a b:form_eq a b=true <-> a=b.
Proof. destruct a,b;split;congruence || discriminate || reflexivity. Qed.
Definition masks f:=
 match f with
 | Code=>[0x2023;0x1023;0x23;0x7063;0x6063;0x5063;0x4063;0x1063;0x63;
           0x100f;0x7073;0x6073;0x5073;0x3073;0x2073;0x1073;0xf;
           0x7013;0x6013;0x4013;0x3013;0x2013;0x13;0x5003;0x4003;0x2003;0x1003;0x3;0x67]
 | Full=>[0x10500073;0x7b200073;0x30200073;0x10200073;0x100073;0x73]
 | Fence=>[0x12000073]
 | Short=>[0x6f;0x17;0x37]
 | Rtype=>[0x2007033;0x2006033;0x2005033;0x2004033;0x2003033;0x2002033;0x2001033;0x2000033;
            0x7033;0x6033;0x40005033;0x5033;0x4033;0x3033;0x2033;0x1033;
            0x40000033;0x33;0x40005013;0x5013;0x1013]
 end.
Definition select f t:=form_eq f (kind t) && existsb (Z.eqb (pin t)) FaultLegal.selectors.
Lemma table f:masks f=map lit (filter (select f) PipelineOperandDecode.rows).
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition code x:=bitSlice x 12 15*4096+x mod 128.
Definition bits x f:=
 match f with
 | Code=>code x
 | Full=>x mod 2^32
 | Fence=>FenceFetch.sf_key x
 | Short=>x mod 128
 | Rtype=>bitSlice x 25 32*33554432+code x
 end.
Lemma key x f:bits x f=RdDecode.pattern x f mod 2^32.
Proof.
 destruct (PipelineDomain.pack x) as (R&C&S).
 destruct f;cbn [bits];[exact (eq_sym C)|reflexivity| |exact (eq_sym S)|unfold code;lia].
 unfold FenceFetch.sf_key. cbn [RdDecode.pattern].
 unfold parts. symmetry. pose proof (bitSlice_bounds 25 32 x) as A. pose proof (bitSlice_bounds 0 15 x) as B.
  change (0<=bitSlice x 25 32<2^7) in A. change (0<=bitSlice x 0 15<2^15) in B.
  rewrite !Zmod_0_l,!Z.shiftl_0_l,!Z.lor_0_l by lia.
  rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ B),(Z.mod_small (bitSlice x 0 15) (2^25) ltac:(lia)).
  apply Z.mod_small. apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl).
  - lia.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - lia.
Qed.
Definition encoded x:=existsb (fun f=>existsb (Z.eqb (bits x f)) (masks f)) [Code;Full;Fence;Short;Rtype].
Lemma decoded x:PipelineTrapOrigin.decoded x <-> encoded x=true.
Proof.
 unfold encoded. rewrite existsb_exists. split.
 - intros (t&T&S&M). exists (kind t). split;[destruct (kind t);cbn;tauto|].
   rewrite table,key,existsb_exists. exists (lit t). split.
   + apply in_map. rewrite filter_In. split;[exact T|].
     unfold select. rewrite andb_true_iff,form_exact,existsb_exists.
     split;[reflexivity|exists (pin t);exact (conj S (Z.eqb_refl _))].
   + rewrite Z.eqb_sym. exact M.
 - intros (f&_&H). rewrite table,key,existsb_exists in H.
   destruct H as (v&V&Y). apply in_map_iff in V as (t&<-&V).
   rewrite filter_In in V. destruct V as [T V].
   unfold select in V. rewrite andb_true_iff,form_exact,existsb_exists in V.
   destruct V as [-> [p [S P]]]. apply Z.eqb_eq in P. subst p.
   exists t. split;[exact T|]. split;[exact S|]. rewrite Z.eqb_sym in Y. exact Y.
Qed.
End PipelineIllegalCauseDecode.
