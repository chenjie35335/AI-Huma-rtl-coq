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
From Huma Require Import HumaDutPipelineSeipStaged HumaDutPipelineSeipBanks HumaDutCsrNormalRead
 HumaDutBankPins HumaDutCsrNormalPins HumaDutCsrNormalBank.
Module PipelineSeipRmw.
Local Open Scope Z_scope.
Import CsrNormalBuffer CsrNormalHistory PipelineSeipSurvivor PipelineSeipCapture PipelineSeipStaged
 PipelineSeipBanks PhysicalEvent.
Definition merge ex value:=
 if op ex =? 2 then Z.lor (src ex) value else
 if op ex =? 3 then Z.land (HumaCsrChecker.inv32 (src ex)) value else src ex.
Definition command ex:= CsrNormalRequest.permits (func ex) (word ex 236687)=true.
Lemma field n a p:table n=Some (a,p) ->
 exists c, CsrNormalRead.shared c /\ BankPins.addr c=a /\ CsrRoute.pre (BankPins.cs c)=p.
Proof.
 intro R. assert (B:In n [34;46;52;53;39;40;41;45;47;48]%nat).
 { clear - R. do 54 (destruct n;[first [discriminate R|cbn;tauto]|]);discriminate R. }
 destruct B as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];inversion R;subst a p.
 - exists BankPins.csr34. split;[exact (CsrNormalRead.bank 34 _ eq_refl eq_refl)|split;reflexivity].
 - exists BankPins.csr46. split;[exact (CsrNormalRead.bank 46 _ eq_refl eq_refl)|split;reflexivity].
 - exists BankPins.csr52. split;[exact (CsrNormalRead.bank 52 _ eq_refl eq_refl)|split;reflexivity].
 - exists BankPins.csr53. split;[exact (CsrNormalRead.bank 53 _ eq_refl eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr39. split;[exact (CsrNormalRead.normal 39 _ eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr40. split;[exact (CsrNormalRead.normal 40 _ eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr41. split;[exact (CsrNormalRead.normal 41 _ eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr45. split;[exact (CsrNormalRead.normal 45 _ eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr47. split;[exact (CsrNormalRead.normal 47 _ eq_refl)|split;reflexivity].
 - exists CsrNormalPins.csr48. split;[exact (CsrNormalRead.normal 48 _ eq_refl)|split;reflexivity].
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
Variable h:nat.
Let ex:=fst(s h).
Hypothesis D:pulse_at env s h j.
Hypothesis F:command ex.
Lemma issued:issue ex=true.
Proof.
 pose proof (proj1 D) as J.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
 unfold command,ex in F |- *. rewrite (CsrNormalRequest.enable _ _ H),(proj1 (proj2 D)),F. reflexivity.
Qed.
Lemma latest:outstanding s j /\ last s j=h.
Proof.
 pose proof (proj1 D) as J.
 pose proof (capture _ _ _ _ _ (DutEdge.previous _ _ _ _ L) D) as Y.
 destruct (interrupted _ _ _ _ L E N T K A W _ _ Y issued) as [R [[U _] _]].
 pose proof (CsrPathProgress.precedence s h j ltac:(lia) issued) as B. exact (conj R (Nat.le_antisymm (last s j) h ltac:(lia) B)).
Qed.
Theorem payload :
 flag old 57254=true /\ word old 235494=word ex 236238 /\
 CsrNormalPort.result old=merge ex (CsrNormalPort.read_csr old).
Proof.
 destruct latest as [R HH]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 pose proof (proj2 (PipelineSeipSurvivor.grant _ _ _ _ L E N T K A) R) as G.
 destruct (CsrNormalHistory.past _ _ _ _ P J (proj2 (live _ _ _ _ P J) R)) as (_&_&Q&U&B).
 unfold packet in Q,U,B. rewrite HH in Q,U,B. fold old ex in Q,U,B.
 pose proof (proj1 D) as X.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h P ltac:(lia))) as [d H].
 split.
 - pose proof (CsrPathRoute.dut _ _ _ _ L E (word old 235494)) as Z.
   fold old st i in Z,G. rewrite G,Z.eqb_refl in Z.
   exact (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ Z)))).
 - split;[exact (eq_trans B (CsrNormalRequest.index _ _ H issued))|].
   unfold CsrNormalPort.result. rewrite Q,U. reflexivity.
Qed.
Theorem actual n a p:table n=Some (a,p) -> selectors old st n ->
 (passes st n <-> (word ex 236238=a -> merge ex (word st p)=word st p)).
Proof.
 intros R C. destruct payload as [On [Addr Data]].
 pose proof (exact_at _ _ _ _ L E N T K A W n a p R C) as At. fold st old in At. rewrite At.
 destruct (field _ _ _ R) as (c&Shared&Ac&Pc).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (Compare:CsrReadonly.write old a=true <-> word ex 236238=a).
 { unfold CsrReadonly.write. rewrite On,Addr,andb_true_l,Z.eqb_eq. reflexivity. }
 assert (Read:word ex 236238=a -> word st p=CsrNormalPort.read_csr old).
 { intro X. rewrite <-Pc. apply (CsrNormalRead.dut _ _ _ H U _ Shared). rewrite Ac. exact (proj2 Compare X). }
 rewrite Data,Compare. split;intros Y Q;specialize (Y Q);now rewrite (Read Q) in *.
Qed.
Theorem ssip:word ex 236238=0x344 ->
 let b:=Z.testbit (word ex 235487) 1 in
 PipelineSeipReplay.apply ex 1 b<>b ->
 ~passes st 37 /\ ~passes st 51.
Proof.
 intros Addr b Bit. destruct latest as [R HH].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (capture _ _ _ _ _ P D) as (J&V&I&Pow&Flush).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h P ltac:(lia))) as [d H].
 assert (Stable:CsrPathAliasWindow.pending_bit s j 1=CsrPathAliasWindow.pending_bit s h 1).
 { apply (PipelineSeipSignal.span _ _ _ h j P ltac:(lia)). intros t Y. split;[apply Pow;lia|].
   destruct (Nat.eq_dec t h) as [->|Ne];[left;exact (CsrPathSerialLive.executed _ _ H V)|].
   destruct (Nat.eq_dec t (S h)) as [->|Ne2];[right;exact I|left;apply Flush;lia]. }
 assert (Z:PipelineSeipLeak.leak env s j).
 { split;[exact R|]. left. unfold PipelineSeipLeak.changes. cbv zeta. unfold packet. rewrite HH. fold ex.
   split;[left;exact (eq_trans (CsrNormalRequest.index _ _ H issued) Addr)|].
    unfold CsrPathAliasWindow.pending_bit in Stable.
   rewrite Stable. exact Bit. }
 destruct (PipelineSeipLeak.readonly _ _ _ _ L E N T K A W) as [M S0].
 split;[intro X;exact (proj2 (proj1 M X) Z)|intro X;exact (proj2 (proj1 S0 X) Z)].
Qed.
End Trace.
End PipelineSeipRmw.
