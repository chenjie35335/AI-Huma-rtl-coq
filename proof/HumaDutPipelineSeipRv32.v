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

Module PipelineSeipRv32.
Import PipelineSeipReference CsrNormalImmediate.
Definition uses old st x n :=
 if on_address old st x 0x144 then (n=?1) && Z.testbit (word old 235491) 1
 else on_address old st x 0x344.
Definition operand st x n:=Z.testbit (source x st) n.
Definition sets old st x n :=
 let b:=Z.testbit (word old 235487) n in
 if uses old st x n then
   if command x=?2 then operand st x n || b else
   if command x=?3 then negb (operand st x n) && b else operand st x n
 else b.
Definition reads old st x n :=
 uses old st x n && ((command x=?2) || (command x=?3)) && negb (operand st x n).
Definition compatible (env:nat->State) (s:nat->IFF) j i :=
 let old:=fst(s j) in let st:=fst(s(S j)) in let x:=Sequential.fetch env s j i in
 (exists n,(n=1 \/ n=5 \/ n=9) /\ reads old st x n=true) -> CsrPathPacket.width s j.
Lemma update_bit old st x n : 0<=n<32 ->
 (reads old st x n=true -> Z.testbit (CsrNormalData.prior st) n=Z.testbit (word old 235487) n) ->
 update old st x n=sets old st x n.
Proof.
 intro N. unfold reads,sets,update,uses.
 assert (F:(if on_address old st x 0x144 then
    if (n=?1) && Z.testbit (word old 235491) 1 then Z.testbit (execute st x) n else Z.testbit (word old 235487) n
    else if on_address old st x 0x344 then Z.testbit (execute st x) n else Z.testbit (word old 235487) n)=
  if uses old st x n then Z.testbit (execute st x) n else Z.testbit (word old 235487) n).
 { unfold uses. destruct (on_address old st x 0x144);reflexivity. }
 rewrite F. fold (uses old st x n). destruct (uses old st x n);[|reflexivity].
 unfold execute,CsrNormalBitMatch.drive,operand.
 destruct (command x=?2),(command x=?3);rewrite ?Z.lor_spec,?Z.land_spec,?inv_bit by lia;
 destruct (Z.testbit (source x st) n);intros H;first [reflexivity|exact (H eq_refl)].
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let i:=Slots.slot (env (S j)).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let x:=Sequential.fetch env s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis W:compatible env s j i.
Lemma prior n : n=1 \/ n=5 \/ n=9 -> reads old st x n=true ->
 Z.testbit (CsrNormalData.prior st) n=Z.testbit (word old 235487) n.
Proof.
 intros N R.
 pose proof (CsrPathPacket.selected_width _ _ _ _ L (StoreRetirement.active _ _ _ _ L E)
    (W (ex_intro _ n (conj N R)))) as V.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (IrqSample.captured _ _ _ _ L) as (X&_&_&D). fold st old in X,D.
 unfold reads,uses in R. apply andb_true_iff in R as [R _]. apply andb_true_iff in R as [R _].
 destruct (on_address old st x 0x144) eqn:S0.
 - apply andb_true_iff in R as [P G]. apply Z.eqb_eq in P. subst n.
   assert (K:BankRef.enabled st 0x144=true) by exact (eq_trans (enabled _ _ _ _ L E _) S0).
   rewrite (CsrPathView.sip d st H V K),X,D,!Z.land_spec,G.
   cbn [Z.testbit]. now rewrite !andb_true_r.
 - assert (K:BankRef.enabled st 0x344=true) by exact (eq_trans (enabled _ _ _ _ L E _) R).
   rewrite (CsrPathView.mip d st H V K),X,!Z.land_spec.
   destruct N as [->|[->| ->]];cbn [Z.testbit];now rewrite !andb_true_r.
Qed.
Definition ok n:=PipelineSeipFull.observed_bit env s j i n=sets old st x n.
Lemma same n:n=1 \/ n=5 \/ n=9 -> (PipelineSeipFull.same env s j i n <-> ok n).
Proof.
 intro N. unfold PipelineSeipFull.same,ok. fold old st x.
 rewrite <- (update_bit old st x n ltac:(lia) (prior n N)). reflexivity.
Qed.
Theorem exact :
 (PhysicalEvent.passes st 37 <-> ok 1 /\ ok 5 /\ ok 9) /\
 (PhysicalEvent.passes st 51 <-> ok 1 /\ ok 5 /\ ok 9).
Proof.
 rewrite <-(same 1 ltac:(auto)),<-(same 5 ltac:(auto)),<-(same 9 ltac:(auto)).
 exact (PipelineSeipFull.exact _ _ _ _ L E).
Qed.
End Trace.
End PipelineSeipRv32.
