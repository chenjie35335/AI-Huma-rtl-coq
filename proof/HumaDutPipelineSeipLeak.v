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
From Huma Require Import HumaDutPipelineSeipSurvivor.
Module PipelineSeipLeak.
Import PipelineSeipSurvivor CsrNormalHistory PipelineSeipReason.
Definition changes (s:nat->IFF) j n :=
 let ex:=packet s j in let old:=fst(s j) in let b:=Z.testbit (word old 235487) n in
 (CsrNormalBuffer.idx ex=0x344 \/
  (CsrNormalBuffer.idx ex=0x144 /\ n=1 /\ Z.testbit (word old 235491) 1=true)) /\
 PipelineSeipReplay.apply ex n b<>b.
Definition leak (env:nat->State) s j:=
 outstanding s j /\
 (changes s j 1 \/ changes s j 5 \/ (flag (env j) 6=false /\ changes s j 9)).
Definition external (env:nat->State) s j:=
 flag (env j) 6=true -> flag (env j) 5=CsrPathCommand.previous env s j.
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
Lemma last:RobSpan.count old=S i.
Proof.
 destruct (CsrPathHead.event _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E
  (PipelineSeipRegister.decoded _ _ _ _ L E N T K A)) as [I [_ J]]. unfold i. rewrite I. exact J.
Qed.
Lemma accept a:CsrPathCommand.accepts s j a=true <->
 outstanding s j /\ CsrNormalBuffer.idx (packet s j)=a.
Proof.
 rewrite <- (PipelineSeipSurvivor.grant _ _ _ _ L E N T K A).
 unfold CsrPathCommand.accepts,CsrPathRoute.grant. fold old.
 rewrite last,Nat.eqb_refl,andb_true_l,andb_true_iff,Z.eqb_eq. tauto.
Qed.
Lemma bit_effect n: effect s j n <-> outstanding s j /\ changes s j n.
Proof.
 unfold effect,changes,PipelineSeipReplay.affects. cbv zeta.
 rewrite orb_true_iff,!andb_true_iff,!accept,Z.eqb_eq. tauto.
Qed.
Lemma incident : ~PipelineSeipFailure.incident env s j i <-> external env s j.
Proof.
 unfold PipelineSeipFailure.incident,external.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 rewrite <- (PipelineSeipFailure.opposite _ _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(lia)).
 fold old. rewrite last. split.
 - intros B D. destruct (Bool.bool_dec (flag (env j) 5) (CsrPathCommand.previous env s j)) as [X|X].
   + exact X.
   + exact (False_rect _ (B (conj eq_refl (conj D X)))).
 - intros X [_ [Y Z]]. exact (Z (X Y)).
Qed.
Lemma latent:extra env s j i <-> leak env s j.
Proof.
 change (RobSpan.count old=S i /\ (effect s j 1 \/ effect s j 5 \/ (flag (env j) 6=false /\ effect s j 9)) <-> leak env s j).
 rewrite last,!bit_effect. unfold leak. tauto.
Qed.
Theorem readonly :
 let ok:=external env s j /\ ~leak env s j in
 (PhysicalEvent.passes st 37 <-> ok) /\ (PhysicalEvent.passes st 51 <-> ok).
Proof.
 intros ok. assert (B:forall a,~PipelineSeipOff.update x a) by (intros a [_ X];congruence).
 pose proof (PipelineSeipReason.local_case _ _ _ _ L E (B _) (B _)) as D.
 cbv zeta in D. fold st i in D. rewrite incident,latent in D. exact D.
Qed.
Theorem victim:leak env s j -> PipelineSeipPrior.past env s j (CsrNormalBuffer.idx (packet s j)).
Proof. intros [R _]. exact (PipelineSeipSurvivor.spill _ _ _ _ L E N T K A W R). Qed.
End Trace.
End PipelineSeipLeak.
