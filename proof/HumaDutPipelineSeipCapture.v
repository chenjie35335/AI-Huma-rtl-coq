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
Module PipelineSeipCapture.
Import CsrNormalBuffer CsrNormalHistory PipelineSeipSurvivor.
Lemma fired p ill: 0<=p<8 -> TrapPriority.select 7 p ill true true=1.
Proof.
 intro B. assert (In p [0;1;2;3;4;5;6;7]) as P by (cbn;lia).
 destruct P as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];destruct ill;reflexivity.
Qed.
Lemma irq d st: observed d st -> RobFlags.kind st O=7 -> CsrIrq.taken st=true ->
 word st 89888=1 /\ CsrNormalBuffer.clear st=false.
Proof.
 intros H D I. pose proof (ModeEvent.flush _ _ H (eq_trans (f_equal (fun b=>b || CsrIrq.synchronous st) I) eq_refl)) as F.
 assert (W:word st 89888=1).
 { rewrite (TrapPriority.encoded _ _ H),D,I,F. apply fired.
   exact (proj1 (good_tap _ _ H 3 TrapPriority.triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))). }
 split;[exact W|]. rewrite (CsrPathProgress.cleared _ _ H).
 unfold BankRead.grant. rewrite W. reflexivity.
Qed.
Definition window (env:nat->State) (s:nat->IFF) h q j :=
 (h<q<j)%nat /\ flag (fst(s h)) 52768=true /\ CsrIrq.taken (fst(s q))=true /\
 (forall t,(h<=t<j)%nat -> MatchDecodeBus.powered (env t)=true) /\
 (forall t,(h<t<j)%nat -> t<>q -> flag (fst(s t)) 89879=false).
Lemma retained init env s j h q: DutTrace.legal init env s j ->
 window env s h q j -> CsrPathWindow.live s h j.
Proof.
 intros L (J&F&I&Pow&Flush).
 assert (Q:forall t,(h<=t<j)%nat -> t<>q -> CsrPathWindow.keep (fst(s t))=true).
 { intros t B Ne.
   destruct (MatchDecodeBus.reset _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d [H Z]].
   assert (Y:flag (fst(s t)) 89879=false).
   { destruct (Nat.eq_dec h t) as [<-|N];[exact (CsrPathSerialLive.executed _ _ H F)|apply Flush;lia]. }
   unfold CsrPathWindow.keep. rewrite (CsrPathProgress.quiet _ _ H Y).
   unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H Z)),(Pow t B). reflexivity. }
 split;[lia|]. split;[exact F|]. intros t B. destruct (Nat.eq_dec t q) as [->|Ne];[|exact (Q t B Ne)].
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as P.
 assert (V:CsrPathWindow.live s h q).
 { split;[lia|]. split;[exact F|]. intros t Z. apply Q;lia. }
 assert (R:CsrPathLink.unflushed s h q) by (intros u U;apply Flush;lia).
 pose proof (proj1 (CsrPathSerialLive.before _ _ _ _ _ P (Pow q B) V R)) as Ty.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H Z]].
 unfold CsrPathWindow.keep. rewrite (proj2 (irq _ _ H Ty I)).
 unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H Z)),(Pow q B). reflexivity.
Qed.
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
Lemma interrupted h q:window env s h q j -> issue (fst(s h))=true ->
 outstanding s j /\ PipelineSeipInterrupted.victim env s j (idx (packet s j)) q.
Proof.
 intros D B. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathWindow.persist _ _ _ _ _ P (retained _ _ _ _ _ _ P D) B) as V.
 pose proof (proj1 (live _ _ _ _ P (CsrPathCommit.positive _ _ _ _ L E)) V) as R.
 split;[exact R|].
 destruct (PipelineSeipSurvivor.spill _ _ _ _ L E N T K A W R) as (r&J&U&_).
 destruct D as (X&_&_&_&Flush).
 pose proof (CsrPathProgress.precedence s h j ltac:(lia) B) as Z.
 pose proof U as ([G _]&_&[_ [F _]]&_).
 destruct (Nat.eq_dec r q) as [->|M];[exact U|].
 rewrite (Flush r ltac:(lia) M) in F. discriminate.
Qed.
End Trace.
End PipelineSeipCapture.
