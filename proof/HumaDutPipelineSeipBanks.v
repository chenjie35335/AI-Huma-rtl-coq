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
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

From Huma Require Import HumaDutPipelineSeipPassive HumaDutPipelineSeipContinuous
 HumaDutPipelineSeipFailure HumaDutCsrPathRequest HumaDutCsrPathRoute HumaDutCsrPathHead
 HumaDutCsrPathClassHistory HumaDutCsrPathField HumaDutStqFastTypeQNoA HumaDutFrontRetired
 HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineSeipRoute HumaDutCsrPathProgress
 HumaDutCsrPathAllocation HumaDutCsrPathSerialLive HumaDutCsrPathLink HumaDutCsrPathWindow 
 HumaDutCsrNormalImmediate HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutPipelineSeipPacket HumaDutPipelineSeipOff HumaDutPipelineSeipAddress
 HumaDutMatchDecodeBus HumaDutRobDoneCapacity HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutNpcRob
 HumaDutGprIqDispatch HumaDutCsrPathRowIssue HumaDutCsrPathField HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathWrite HumaDutCsrPathBits HumaDutCsrPathReads HumaDutCsrNormalPort HumaDutCsrNormalReadDut HumaDutStatusBits HumaDutCsrPathZicsr HumaDutCsrNormalImmediate HumaDutCsrNormalAlias.
From Huma Require Import HumaDutPipelineSeipReplay HumaDutPipelineSeipMasked HumaDutPipelineSeipPrior.
From Huma Require Import HumaDutCsrNormalBitMatch HumaDutCsrNormalAligned HumaDutCsrNormalData
 HumaDutCsrPathMachine HumaDutCsrPathSupervisor HumaDutCsrPathPermit HumaDutModeTrace.
From Huma Require Import HumaDutPipelineSeipReference.
From Huma Require Import HumaDutPipelineSeipFull HumaDutCsrPathPacket HumaDutCsrPathView HumaDutCsrNormalReadResult HumaCsrChecker.
From Huma Require Import HumaDutPipelineSeipRv32 HumaDutPipelineSeipInterrupted HumaDutPipelineSeipReason.
From Huma Require Import HumaDutPipelineSeipGrant HumaDutPipelineSeipZicsr HumaDutCsrPathBundle.

From Huma Require Import HumaDutPipelineSeipIssued.
From Huma Require Import HumaDutPipelineSeipProgress HumaDutPipelineSeipImmediate HumaDutPipelineSeipOwner.
From Huma Require Import HumaDutPipelineSeipActive HumaDutPipelineSeipDecode HumaDutPipelineSeipKnownBus
 HumaDutStqFastTypeLink HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutSqNextReplay
 HumaDutRobDonePhysical HumaDutGprOrigin HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrNormalRequest HumaDutPipelineSeipRegister HumaDutTrapPriority.
From Huma Require Import HumaDutPipelineSeipSurvivor HumaDutPipelineSeipLeak HumaDutPipelineSeipHandshake
 HumaDutReadZero.
From Huma Require Import HumaDutPipelineSeipCapture.
From Huma Require Import HumaDutPipelineSeipResidual.
From Huma Require Import HumaDutPipelineSeipTrigger HumaDutPipelineSeipFront HumaDutCsrPathMachineHeld
 HumaDutCsrPathAliasWindow HumaDutIrqDeleg HumaDutIrqSources HumaDutIrqWinner HumaDutIrqAllow
 HumaDutIrqEnabled HumaCsr.
From Huma Require Import HumaDutPipelineSeipMeip HumaDutCsrPathStep HumaDutCsrPathInject
 HumaDutCsrPathAliasPending HumaDutCsrPathWrite.
From Huma Require Import HumaDutPipelineSeipSignal HumaDutPipelineSeipBranch.
From Huma Require Import HumaDutPipelineSeipStaged HumaDutBankStep HumaDutBankPins HumaDutBankDut
 HumaDutCsrNormalBank HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPipelineSeipStatic.
Module PipelineSeipBanks.
Local Open Scope Z_scope.
Import PipelineSeipStatic PhysicalEvent.
Definition table (n:nat) :=
 match n with
  | 34%nat => Some (0x340,232777)
  | 46%nat => Some (0x105,232805)
  | 52%nat => Some (0x140,232803)
  | 53%nat => Some (0x180,232800)
  | 39%nat => Some (0x341,232770)
  | 40%nat => Some (0x342,232768)
  | 41%nat => Some (0x343,232779)
  | 45%nat => Some (0x142,232801)
  | 47%nat => Some (0x141,232802)
  | 48%nat => Some (0x143,232804)
  | _ => None
 end.
Definition selectors old st n :=
 match CsrNormalPins.lookup n with Some _=>CsrIrq.arbitration old st | _=>True end.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=Sequential.fetch env s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Hypothesis W:CsrPathRequest.write x=false.
Lemma exact_at n a p: table n=Some (a,p) -> selectors old st n ->
 (passes st n <-> (CsrReadonly.write old a=true -> CsrNormalPort.result old=word st p)).
Proof.
 intros R C. assert (B:In n [34;46;52;53;39;40;41;45;47;48]%nat).
 { clear - R. do 54 (destruct n;[first [discriminate R|cbn;tauto]|]);discriminate R. }
 destruct B as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];inversion R;subst a p.
 - exact (bank _ _ _ _ L E N T K A W 34%nat BankPins.csr34 ltac:(lia) eq_refl eq_refl eq_refl).
 - exact (bank _ _ _ _ L E N T K A W 46%nat BankPins.csr46 ltac:(lia) eq_refl eq_refl eq_refl).
 - exact (bank _ _ _ _ L E N T K A W 52%nat BankPins.csr52 ltac:(lia) eq_refl eq_refl eq_refl).
 - exact (bank _ _ _ _ L E N T K A W 53%nat BankPins.csr53 ltac:(lia) eq_refl eq_refl eq_refl).
 - exact (normal _ _ _ _ L E N T K A W 39%nat CsrNormalPins.csr39 ltac:(lia) eq_refl eq_refl C).
 - exact (normal _ _ _ _ L E N T K A W 40%nat CsrNormalPins.csr40 ltac:(lia) eq_refl eq_refl C).
 - exact (normal _ _ _ _ L E N T K A W 41%nat CsrNormalPins.csr41 ltac:(lia) eq_refl eq_refl C).
 - exact (normal _ _ _ _ L E N T K A W 45%nat CsrNormalPins.csr45 ltac:(lia) eq_refl eq_refl C).
 - exact (normal _ _ _ _ L E N T K A W 47%nat CsrNormalPins.csr47 ltac:(lia) eq_refl eq_refl C).
 - exact (normal _ _ _ _ L E N T K A W 48%nat CsrNormalPins.csr48 ltac:(lia) eq_refl eq_refl C).
Qed.
Theorem residual h n a p:table n=Some (a,p) -> selectors old st n ->
 PipelineSeipStaged.pulse_at env s h j -> CsrNormalBuffer.func (fst(s h))=5 ->
 (passes st n <-> (word (fst(s h)) 236238=a -> CsrNormalBuffer.src (fst(s h))=word st p)).
Proof.
 intros R C D F. destruct (PipelineSeipStaged.command _ _ _ _ L E N T K A W h D F) as (On&Addr&Data).
 rewrite (exact_at _ _ _ R C). unfold CsrReadonly.write. fold old in On,Addr,Data.
 rewrite On,Addr,Data,andb_true_l,Z.eqb_eq. reflexivity.
Qed.
Theorem previous n a p:table n=Some (a,p) -> selectors old st n ->
 ~passes st n -> PipelineSeipPrior.past env s j a.
Proof.
 intros R C Z. rewrite (exact_at _ _ _ R C) in Z.
 destruct (CsrReadonly.write old a) eqn:F;[|exfalso;apply Z;discriminate].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 unfold CsrReadonly.write,old in F. rewrite (BankRead.grant_value _ _ H) in F.
 destruct (andb_prop _ _ F) as [D B]. apply Z.eqb_eq in B. destruct (andb_prop _ _ D) as [_ V].
 pose proof (proj1 (PipelineSeipSurvivor.live _ _ _ _ P J) V) as X.
 destruct (CsrNormalHistory.past _ _ _ _ P J V) as (_&_&_&_&Addr).
 rewrite B in Addr. rewrite Addr. exact (PipelineSeipSurvivor.spill _ _ _ _ L E N T K A W X).
Qed.
End Trace.
End PipelineSeipBanks.
