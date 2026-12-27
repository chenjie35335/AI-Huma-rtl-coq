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
From Huma Require Import HumaDutPipelineZicsrReads HumaDutCsrPathPendingHold HumaDutCsrPathGroupDone
 HumaDutCsrPathCompletion HumaDutWbRobNonzero HumaDutGprLast HumaDutPipelineSeipOwner HumaDutCsrPathGprRoute.
Module PipelineZicsrPulse.
Import CsrPathAliasWindow CsrPathReadFamily Bus.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let h:=PipelineZicsrSample.cycle s (Prf.preg old i) j.
Let p:=Nat.pred j.
Definition quiet b:=ext (env p) b=true -> data (env p) b=pending_bit s p b.
Definition pins:=match f with
 | Changing CsrPathAliasRead.MIP=>quiet 11 /\ quiet 9 /\ quiet 7
 | Changing CsrPathAliasRead.SIP=>Z.testbit (word old 235491) 9=true -> quiet 9
 | _=>True end.
Definition registers:= if PipelineZicsrPlain.bypass env s j then True else
 if PipelineZicsrBypass.pending f then
   if flag (fst(s p)) 236994 then PipelineZicsrReads.pins env s j else pins
 else PipelineZicsrReadState.visible old f.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma time:bitSlice x 7 12<>0 -> flag (fst(s p)) 236994=false ->
 h=p /\ (0<p<j)%nat /\ run env s p j.
Proof.
 intro NZ. destruct O as (E&T&K&Rest). pose proof (Rest Y) as A.
 pose proof (proj2 (PipelineZicsrPermit.arbitration _ _ _ _ L E N T K) Y) as Arb.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as Rel. fold old i x in Rel.
 pose proof (PipelineZicsrResult.request _ _ _ _ L E N T Arb K A NZ) as Writes.
 pose proof (PipelineZicsrRead.decoded _ _ _ _ L E N T K A) as D.
 assert (Addr:a=address f) by exact (PipelineZicsrRegisters.lookup _ A).
 pose proof (PipelineZicsrSample.window _ _ _ _ i f L E T
   (eq_ind_r (fun y=>CsrPathRequest.candidate y=true) K Rel)
   (eq_ind_r (fun y=>bitSlice y 20 32=address f) Addr Rel) Writes N D) as W.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSeipOwner.contract _ _ _ _ _ L E N D) as G.
 pose proof (proj1 (proj1 (orb_false_iff _ _) T)) as IRQ.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ (proj1 G)
   (eq_ind_r (fun y=>CsrPathRequest.candidate y=true) K Rel)) as (t&m&Orig&_).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P Orig)) as B.
 destruct (PipelineZicsrSample.packet _ _ _ _ _ f L E T
   (eq_ind_r (fun y=>CsrPathRequest.candidate y=true) K Rel)
   (eq_ind_r (fun y=>bitSlice y 20 32=address f) Addr Rel) Writes N D) as [Nam [Del _]].
 destruct (GprLast.final _ _ _ _ _ L E IRQ Nam Del) as (u&b&w&z&U&Time&Clear&J&_).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P B U) as [<- <-].
 intro R. assert (H:h=p).
 { transitivity z;[exact (PipelineZicsrSample.found _ _ _ _ J)|]. pose proof (proj1 J) as Z.
   unfold p. destruct (Nat.eq_dec z (Nat.pred j));[assumption|].
   pose proof (proj1 (CsrPathPendingHold.blocked _ _ _ _ _ _ _ _ L E D Orig
      ltac:(exact (conj (proj1 Time) (Nat.le_lt_trans _ _ _ (proj2 Time) Z))) Clear p ltac:(unfold p;lia))) as Q. congruence. }
 split;[exact H|rewrite <-H;exact W].
Qed.
Lemma transient:(0<p<j)%nat -> run env s p j ->
 forall b,0<=b<32 -> (PipelineZicsrEndpoints.same s p j b <-> quiet b).
Proof.
 intros J R b I. unfold quiet,PipelineZicsrEndpoints.same.
 destruct (R p ltac:(lia)) as [P F].
 assert (JJ:j=S p) by (unfold p in *;lia).
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 rewrite JJ in D |- *. rewrite (CsrPathAliasWindow.step _ _ _ _ _ D P F I).
 destruct (ext (env p) b);intuition congruence.
Qed.
Lemma direct:PipelineZicsrReads.registers env s j <-> registers.
Proof.
 unfold registers. destruct (flag (fst(s p)) 236994) eqn:R;[reflexivity|].
 rewrite <-(PipelineZicsrReads.endpoint _ _ _ _ L N O Y).
 unfold PipelineZicsrEndpoints.registers. fold old i x a f h.
 destruct (PipelineZicsrPlain.bypass env s j) eqn:B;[reflexivity|].
 destruct (PipelineZicsrBypass.pending f) eqn:P;[|reflexivity].
 unfold PipelineZicsrPlain.bypass in B. apply orb_false_iff in B.
 destruct (time (proj1 (Z.eqb_neq _ _) (proj1 B)) R) as [Heq [J V]]. rewrite Heq.
 pose proof (transient J V) as HH. unfold pins. destruct f as [c|[]| | ];try discriminate;cbn [PipelineZicsrEndpoints.bits].
 - rewrite (HH 9 ltac:(lia)). reflexivity.
 - rewrite (HH 11 ltac:(lia)),(HH 9 ltac:(lia)),(HH 7 ltac:(lia)). reflexivity.
Qed.
Definition result:=if CsrPathRequest.write x then
 (if PipelineZicsrTail.group a then
   if (a=?0x301)||(bitSlice x 7 12=?0) then PipelineZicsrTail.reduced env s j else PipelineZicsrWrites.lowbit env s j
 else if (a=?0x300)||(a=?0x100) then PipelineZicsrWrites.status env s j
 else if (a=?0x344)||(a=?0x144) then PipelineZicsrExtWrite.reduced env s j /\ registers
 else if a=?0x302 then PipelineZicsrDelegated.reduced env s j
 else PipelineZicsrWrites.plain env s j)
 else PipelineZicsrReads.idle env s j /\ registers.
Theorem exact:PipelineZicsrEndpoints.result env s j <-> result.
Proof.
 rewrite (PipelineZicsrReads.exact _ _ _ _ L N O Y).
 unfold PipelineZicsrReads.result,result. fold old i x a.
 destruct (CsrPathRequest.write x) eqn:W.
 - destruct (PipelineZicsrTail.group a);[reflexivity|]. destruct ((a=?0x300)||(a=?0x100));[reflexivity|].
   destruct ((a=?0x344)||(a=?0x144));[rewrite direct|];reflexivity.
 - rewrite direct. reflexivity.
Qed.
End Step.
End PipelineZicsrPulse.
