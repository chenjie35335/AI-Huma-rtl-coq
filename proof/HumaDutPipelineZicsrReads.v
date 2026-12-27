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
From Huma Require Import HumaDutPipelineZicsrStatusBits HumaDutPipelineZicsrExtWrite HumaDutStatusShadow.
From Huma Require Import HumaDutPipelineZicsrStatusWrite HumaDutPipelineZicsrStatusZero HumaDutPipelineStatusData.
From Huma Require Import HumaDutPipelineZicsrBlind HumaDutCsrNormalTrim.
From Huma Require Import HumaDutPipelineZicsrTail.
From Huma Require Import HumaDutPipelineZicsrWrites HumaDutPrf HumaDutArb HumaDutPrfBank
 HumaDutArbReplay HumaDutStqDataProducer HumaDutStqDataForward HumaDutPipelineZicsrResult
 HumaDutPipelineZicsrValue HumaDutPipelineZicsrPins HumaDutCsrPathAliasWindow HumaDutCsrPathReadBanks HumaDutCsrPathHeld.
Module PipelineZicsrReads.
Import Bus CsrPathReadFamily.
Definition forwarded old i:=
 let p:=Prf.preg old i in
 if p=?0 then 0 else if StqDataForward.late old p then Arb.merge old p Arb.ports else PrfBank.read old p.
Lemma port init env s j i (L:DutTrace.legal init env s (S j))
 (E:Priority.event (env j) (env (S j)) (fst(s j)) i):
 forwarded (fst(s j)) i=ArbReplay.read s j i.
Proof.
 unfold forwarded,ArbReplay.read. cbv zeta. set (p:=Prf.preg (fst(s j)) i).
 change ((if p=?0 then 0 else if StqDataForward.late (fst (s j)) p then Arb.merge (fst (s j)) p Arb.ports else PrfBank.read (fst (s j)) p)= (if p=?0 then 0 else ArbReplay.replay s p j)).
 destruct (p=?0) eqn:B;[reflexivity|]. apply Z.eqb_neq in B.
 assert (Q:0<=p<128) by exact (bitSlice_bounds 95 102 (word (fst(s j)) (Dest.row i))).
 rewrite <-(StqDataProducer.history _ _ _ _ p L ltac:(lia)).
 exact (eq_sym (StqDataProducer.edge _ _ _ _ p L (proj1 (proj2 E)) Q)).
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let h:=PipelineZicsrSample.cycle s (Prf.preg old i) j.
Definition pin b:=Z.testbit (forwarded old i) b=Z.testbit (word old 235487) b.
Definition pins:=match f with
 | Changing CsrPathAliasRead.MIP=>pin 11 /\ pin 9 /\ pin 7
 | Changing CsrPathAliasRead.SIP=>Z.testbit (word old 235491) 9=true -> pin 9
 | _=>True end.
Definition registers:= if PipelineZicsrPlain.bypass env s j then True else
 if PipelineZicsrBypass.pending f then pins else PipelineZicsrReadState.visible old f.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma endpoint:PipelineZicsrEndpoints.registers env s j <-> registers.
Proof.
 unfold PipelineZicsrEndpoints.registers,registers. fold old i x a f h.
 destruct (PipelineZicsrPlain.bypass env s j) eqn:B;[reflexivity|].
 destruct (PipelineZicsrBypass.pending f) eqn:P;[|reflexivity].
 assert (NZ:bitSlice x 7 12<>0).
 { unfold PipelineZicsrPlain.bypass in B. apply orb_false_iff in B. exact (proj1 (Z.eqb_neq _ _) (proj1 B)). }
 destruct O as (E&T&K&Rest). pose proof (Rest Y) as A.
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Rel. fold old i x in Rel.
 pose proof (PipelineZicsrResult.request _ _ _ _ L E N T Arb K A NZ) as Writes.
 pose proof (PipelineZicsrRead.decoded _ _ _ _ L E N T K A) as D.
 assert (Addr:a=address f) by exact (PipelineZicsrRegisters.lookup _ A).
 assert (V:ArbReplay.read s j i=value_at (fst(s h)) f).
 { refine (PipelineZicsrSample.actual _ _ _ _ i f L E T _ _ Writes N D).
   - fold old. rewrite Rel. exact K.
   - fold old. rewrite Rel. exact Addr. }
 assert (W:(0<h<j)%nat /\ CsrPathAliasWindow.run env s h j).
 { refine (PipelineZicsrSample.window _ _ _ _ i f L E T _ _ Writes N D).
   - fold old. rewrite Rel. exact K.
   - fold old. rewrite Rel. exact Addr. }
 pose proof (CsrPathReadFamily.span _ _ _ _ _ (CsrPathReadBanks.Shared CsrPathHeld.MIDeleg)
   (DutEdge.previous _ _ _ _ L) (Nat.lt_le_incl _ _ (proj2 (proj1 W))) (proj2 W)) as M.
 change (word (fst(s h)) 235491=word old 235491) in M.
 assert (Data:forwarded old i=value_at (fst(s h)) f) by exact (eq_trans (port _ _ _ _ i L E) V).
 unfold pins,pin. rewrite Data.
 destruct f as [c|[]| | ];try discriminate;try reflexivity.
 cbn [value_at CsrPathAliasRead.value_at]. rewrite M,!Z.land_spec.
 change (Z.testbit 0x222 9) with true. rewrite andb_true_r.
 split;intros H J;specialize (H J).
 - rewrite J,andb_true_r. exact H.
 - change (Z.testbit (word old 235491) 9=true) in J. rewrite J,andb_true_r in H. exact H.
Qed.
Definition idle:=if flag old 57254 then PipelineZicsrBuffered.retained old (env j)
 else Seip.stable (env j) old.
Definition result:=if CsrPathRequest.write x then
 (if PipelineZicsrTail.group a then
   if (a=?0x301)||(bitSlice x 7 12=?0) then PipelineZicsrTail.reduced env s j else PipelineZicsrWrites.lowbit env s j
 else if (a=?0x300)||(a=?0x100) then PipelineZicsrWrites.status env s j
 else if (a=?0x344)||(a=?0x144) then PipelineZicsrExtWrite.reduced env s j /\ registers
 else if a=?0x302 then PipelineZicsrDelegated.reduced env s j
 else PipelineZicsrWrites.plain env s j)
 else idle /\ registers.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 rewrite (PipelineZicsrWrites.exact _ _ _ _ L N O Y).
 unfold result,PipelineZicsrWrites.result. fold old i x a.
 destruct (CsrPathRequest.write x) eqn:W.
 - unfold PipelineZicsrWrites.writes. fold old i x a. destruct (PipelineZicsrTail.group a);[reflexivity|]. destruct ((a=?0x300)||(a=?0x100));[reflexivity|]. destruct ((a=?0x344)||(a=?0x144));[rewrite <-endpoint|];reflexivity.
 - unfold PipelineZicsrEndpoints.result,PipelineZicsrPlain.bank,PipelineZicsrPlain.direct,idle.
   rewrite <-endpoint. fold old i x. rewrite W. destruct (flag old 57254);reflexivity.
Qed.
End Step.
End PipelineZicsrReads.
