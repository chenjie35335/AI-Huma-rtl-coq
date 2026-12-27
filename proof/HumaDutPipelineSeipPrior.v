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

From Huma Require Import HumaDutPipelineSeipInterrupted HumaDutTrapPriority
 HumaDutStqFastTypePf HumaDutMatchExtract HumaDutRobDoneCommit HumaDutStqWrite.
Module PipelineSeipPrior.
Import PipelineSeipInterrupted PipelineSeipOff.
Lemma no_fetch_fault init env s q :
 DutTrace.legal init env s (S q) ->
 let st:=fst(s q) in Priority.event (env q) (env (S q)) st O ->
 RobFlags.kind st O=7 ->
 RobFlags.on st O 15=false /\ 0<=TrapPriority.pages st<4.
Proof.
 intros L st E K.
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) as X.
 destruct (PipelineSeipPacket.clear _ _ _ _ _ L E K X) as (NZ&_&_&_&F).
 assert (B:StqWrite.cut (word st (Dest.row O)) 15 1=0).
 { destruct q;[contradiction|].
   exact (eq_trans (StqFastTypePf.read _ _ _ _ O (DutEdge.previous _ _ _ _ L) ltac:(lia)) F). }
 split.
 - change ((StqWrite.cut (word st (Dest.row O)) 15 1=?1)=false). rewrite B. reflexivity.
 - set (a:=word st (Dest.row O)) in *.
   change (0<=bitSlice a 13 16<4).
   assert (D:StqWrite.cut (bitSlice a 13 16) 2 1=0).
   { exact (eq_trans (MatchExtract.nested a 13 3 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) B). }
   pose proof (bitSlice_bounds 13 16 a) as R. change (0<=bitSlice a 13 16<8) in R.
   set (z:=bitSlice a 13 16) in *.
   assert (Y:In z [0;1;2;3;4;5;6;7]) by (cbn;lia).
   destruct Y as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];try discriminate;lia.
Qed.
Definition reason st:=CsrIrq.taken st=true \/ 1<=TrapPriority.pages st<4.
Definition past (env:nat->State) (s:nat->IFF) j a :=
 exists q,(S q<j)%nat /\ victim env s j a q /\
 RobFlags.on (fst(s q)) O 15=false /\ reason (fst(s q)).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma previous a: pending s j i a -> past env s j a.
Proof.
 intro P. destruct (earlier _ _ _ _ a L E P) as [q V].
 pose proof V as (W&R&[K [F D]]&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as U.
 destruct (no_fetch_fault _ _ _ _ U R K) as [B Z].
 exists q. split.
 - destruct (Nat.eq_dec j (S q)) as [->|N];[|lia].
   exact (False_rect _ (RobCommit.after_reset_or_flush _ _ _ _ _ L
     (or_intror (conj (proj1 (proj2 R)) F)) E)).
 - split;[exact V|]. split;[exact B|]. destruct D as [A|A];[left;exact A|right;lia].
Qed.
Definition absent a:=~update x a /\ ~past env s j a.
Lemma inactive_at a:absent a -> inactive s j i x a.
Proof. intros [D F]. split;[exact D|intro Y;exact (F (previous a Y))]. Qed.
Theorem masks : StqFastTypeQNoA.rv32im s j ->
 absent 0x344 -> absent 0x144 ->
 (PhysicalEvent.passes st 37 <-> CsrPathExact.required env s j i) /\
 (PhysicalEvent.passes st 51 <-> CsrPathExact.required env s j i).
Proof.
 intros N A B. exact (PipelineSeipOff.masks _ _ _ _ L E N (inactive_at _ A) (inactive_at _ B)).
Qed.
End Trace.
End PipelineSeipPrior.
