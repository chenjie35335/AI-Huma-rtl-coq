From Huma Require Import HumaDutPipelineZicsrFetch.
From Huma Require Import HumaDutPipelineZicsrSide.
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
From Huma Require Import HumaDutPipelineZicsrTop HumaDutPipelineZicsrBanks
 HumaDutPipelineZicsrStale HumaDutPipelineZicsrPermit HumaDutCsrPathBundle.
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrNormalImmediate HumaDutCsrNormalReadResult.
From Huma Require Import HumaDutPipelineZicsrPending.
From Huma Require Import HumaDutCsrPathPermit HumaDutCsrPathAccess.
From Huma Require Import HumaDutPipelineZicsrEnable.
From Huma Require Import HumaDutPipelineZicsrEpc HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrVector HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineStatusDelta HumaDutPipelineStatusWrite.
From Huma Require Import HumaDutPipelineZicsrReturn.
From Huma Require Import HumaDutPipelineZicsrReadOnly.
From Huma Require Import HumaDutPipelineZicsrWideTrap HumaDutPipelineZicsrWideBank HumaDutPipelineWideMasks.
From Huma Require Import HumaDutPipelineZicsrRetire HumaDutPipelineZicsrReadState HumaDutPipelineZicsrBankPrior
 HumaDutPipelineZicsrReadPending HumaDutPipelineZicsrReadTrap HumaDutPipelineStaleMasks HumaDutCsrNormalPort HumaDutCsrNormalBitMatch.
From Huma Require Import HumaDutPipelineZicsrBefore HumaDutPipelineZicsrBypass HumaDutPipelineZicsrSample.
From Huma Require Import HumaDutPipelineZicsrBuffered HumaDutCsrNormalPort.
From Huma Require Import HumaDutPipelineZicsrEndpoints HumaDutPipelineZicsrPlain HumaDutPipelineZicsrRaw
 HumaDutCsrNormalReadDut HumaDutCsrPathMachine HumaDutCsrNormalData HumaDutCsrWrite HumaDutCsrPathReadFamily
 HumaDutPipelineZicsrRegisters HumaDutPipelineZicsrBypass HumaDutPipelineZicsrPermit HumaDutCsrPathPermit
 HumaDutCsrPathAccess HumaDutSeip HumaDutCsrNormalPort HumaDutTrapNextIrq.
From Huma Require Import HumaCsrChecker HumaDutPipelineZicsrNarrow HumaDutIrqDeleg HumaDutCsrPathMachineMask
 HumaDutCsrPathMachineHeld HumaDutCsrPathTrapHeld HumaDutCsrPathCommit HumaDutCsrPathAliasRead
 HumaDutCsrNormalPort HumaDutCsrPathSource HumaDutCsrPathZicsr HumaDutPipelineStoreMasks.
From Huma Require Import HumaDutPipelineZicsrPlainWrite HumaDutCsrPathSStatus HumaDutCsrNormalPins HumaDutBankPins HumaStoreChecker HumaDutStatusBits
 HumaDutPipelineZicsrVector HumaDutPipelineZicsrDelegate HumaDutPipelineZicsrSide.
From Huma Require Import HumaDutPipelineZicsrSpecialWrite.
From Huma Require Import HumaDutPipelineZicsrLowWrite HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrDelegated HumaDutCsrPathReads HumaDutCsrPathWrite.
Module PipelineZicsrExtWrite.
Import CsrNormalPort CsrNormalBitMatch Bus.
Lemma wide old pins a:a=0x344 \/ a=0x144 ->
 (PipelineZicsrRetire.adjusted pins old a <-> PipelineWideMasks.ok37 pins old a).
Proof.
 intro A. split;[intros (_&_&_&_&K);exact K|]. intro K.
 refine (conj _ (conj _ (conj _ (conj _ K)))).
 - unfold PipelineZicsrWideBank.agrees,PipelineZicsrWideBank.same. intuition congruence.
 - intros f E. destruct A as [->| ->];destruct f;discriminate.
 - unfold PipelineWideMasks.ok33. intuition congruence.
 - unfold PipelineWideMasks.ok38. intuition congruence.
Qed.
Definition soft c u q b:= reads c b u=true -> Z.testbit q b=false.
Lemma visible c u q b:0<=b<32 ->
 (Z.testbit (drive c u q) b=Z.testbit (drive c u 0) b <-> soft c u q b).
Proof. intro B. rewrite (CsrNormalBitMatch.visible _ _ _ _ _ B),Z.bits_0. reflexivity. Qed.
Definition written c u current:=
 if c=?2 then Z.testbit u 9 || current else if c=?3 then negb (Z.testbit u 9) && current else Z.testbit u 9.
Lemma drive9 c u q:Z.testbit (drive c u q) 9=written c u (Z.testbit q 9).
Proof. unfold drive,written. destruct (c=?2),(c=?3);rewrite ?Z.lor_spec,?Z.land_spec,?HumaCsrChecker.inv_bit by lia;reflexivity. Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let q:=word old 235487.
Let c:=CsrNormalImmediate.command x.
Let imm:=(4<=?LoadHistory.funct3 x).
Let mask:=if imm then CsrNormalImmediate.zimm x else operand old.
Let pins:=env j.
Definition strip:=CsrPathRequest.write x && PipelineZicsrRetire.pending x.
Definition reduced:=
 if a=?0x344 then
  if PipelineZicsrBefore.wide old x then
    soft c mask q 1 /\ soft c mask q 5 /\
      (if flag pins 6 then flag pins 5=written c mask false else soft c mask q 9)
  else flag pins 6=true -> flag pins 5=written c mask (Z.testbit q 9)
 else Seip.stable pins old /\ (PipelineZicsrBefore.wide old x=true ->
   Z.testbit (word old 235491) 1=true -> soft c mask q 1).
Definition result:=if strip then reduced /\ PipelineZicsrEndpoints.registers env s j
 else PipelineZicsrDelegated.result env s j.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Hypothesis W:CsrPathRequest.write x=true.
Lemma commit:ctrl old=c /\ operand old=mask.
Proof. split;[exact (PipelineZicsrPlainWrite.command _ _ _ _ L N O Y W)|exact (PipelineZicsrDelegated.issued _ _ _ _ L N O Y W)]. Qed.
Lemma read:a=0x344 -> read_csr old=q.
Proof.
 intro A. destruct O as (E&T&K&Rest).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj2 (PipelineZicsrRaw.linked _ _ _ _ L E N T K (Rest Y) W)) as J.
 pose proof (CsrNormalReadDut.bus d old H) as X. fold old i x a in J. rewrite J,A in X.
 cbn [Z.eqb Pos.eqb] in X;rewrite ?Z.lor_0_l,?Z.lor_0_r in X. exact X.
Qed.
Lemma sip:a=0x144 -> Z.testbit (word old 235491) 1=true -> Z.testbit (read_csr old) 1=Z.testbit q 1.
Proof.
 intros A B. destruct O as (E&T&K&Rest).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
 pose proof (proj2 (PipelineZicsrRaw.both _ _ _ _ L E N T Arb K (Rest Y) W 0x144)) as J.
 fold old i x a in J. rewrite A,Z.eqb_refl in J. rewrite (CsrPathReads.supervisor_dut d old H J).
 rewrite !Z.land_spec,B. change (Z.testbit 0x222 1) with true. now rewrite !andb_true_r.
Qed.
Lemma bank:PipelineZicsrRetire.pending x=true ->
 (PipelineZicsrPlain.bank env s j <-> reduced).
Proof.
 intro P. rewrite <-PipelineZicsrPlain.bank_exact. unfold PipelineZicsrBefore.injection.
 fold old i x a pins. rewrite W,P.
 assert (A:a=0x344 \/ a=0x144) by (unfold PipelineZicsrRetire.pending in P;rewrite orb_true_iff,!Z.eqb_eq in P;exact P).
 destruct commit as [C U].
 assert (D:CsrNormalPort.result old=drive c mask (read_csr old)).
 { rewrite <-C,<-U. reflexivity. }
 unfold reduced. destruct (PipelineZicsrBefore.wide old x) eqn:B.
 - rewrite (wide _ _ _ A). unfold PipelineWideMasks.ok37,PipelineWideMasks.result,PipelineZicsrRaw.result.
   rewrite D,C,U. fold q.
   destruct A as [A|A];rewrite A;cbn [Z.eqb Pos.eqb].
   + rewrite (read A),(visible _ _ _ 1 ltac:(lia)),(visible _ _ _ 5 ltac:(lia)).
     destruct (flag pins 6).
     * now rewrite (drive9 _ _ 0),Z.bits_0.
     * rewrite (visible _ _ _ 9 ltac:(lia)). reflexivity.
   + rewrite (visible _ _ _ 1 ltac:(lia)).
     unfold soft,Seip.stable. fold q. split.
     * intros [U1 U2]. split;[exact U2|]. intros _ X H.
       rewrite <-(sip A X). exact (U1 (conj eq_refl X) H).
     * intros [U2 U1]. split;[|exact U2]. intros [_ X] H.
       rewrite (sip A X). exact (U1 eq_refl X H).
 - unfold PipelineZicsrPending.synchronized. fold a. destruct A as [A|A];rewrite A;cbn [Z.eqb Pos.eqb].
   + rewrite D,(read A),drive9. reflexivity.
   + split;[intro H;split;[exact H|discriminate]|intros [H _];exact H].
Qed.
End Step.
Theorem exact init env s j (L:DutTrace.legal init env s (S j)) (N:StqFastTypeQNoA.rv32im s j)
 (O:PipelineZicsrRetire.operation env s j) (Y:PipelineZicsrPermit.normal env s j):
 PipelineZicsrEndpoints.result env s j <-> result env s j.
Proof.
 unfold result. destruct (strip env s j) eqn:B;[|exact (PipelineZicsrDelegated.exact _ _ _ _ L N O Y)].
 unfold strip in B. apply andb_true_iff in B as [W A].
 unfold PipelineZicsrEndpoints.result. rewrite (bank _ _ _ _ L N O Y W A). reflexivity.
Qed.
End PipelineZicsrExtWrite.
