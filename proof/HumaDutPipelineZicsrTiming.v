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
From Huma Require Import HumaDutPipelineZicsrPulse HumaDutPipelineLastHit HumaDutPipelineLsu HumaDutGprLastPath
 HumaDutCsrPathClassHistory HumaDutWbRobTransition HumaDutWbRobExclusive HumaDutRobDonePhysical HumaDutArbResults
 HumaDutArbIssue HumaDutArbExec HumaDutRobDoneIndex.
Module PipelineZicsrTiming.
Import CsrPathAliasWindow CsrPathReadFamily Bus.
(* Only walk back through contiguous recovery cycles on which this ROB row
   had already completed. The first earlier cycle is the CSR sample. *)
Definition incomplete st n:=Z.testbit (RobIndex.phy_pending st n) 0.
Fixpoint sample (s:nat->IFF) n j :=
 match j with
 | O => O
 | S k => if flag (fst(s k)) 236994 && negb (incomplete (fst(s k)) n)
          then sample s n k else k
 end.
Lemma at_sample s n j r : (r<j)%nat -> WbRobTransition.waiting (fst(s r)) n ->
 (forall q,(r<q<j)%nat -> flag (fst(s q)) 236994=true /\ RobIndex.phy_pending (fst(s q)) n=0) ->
 sample s n j=r.
Proof.
 intros B X. change (incomplete (fst(s r)) n=true) in X.
 induction j as [|k IH];intro T;[lia|]. cbn [sample].
 destruct (Nat.eq_dec r k) as [->|H].
 - setoid_rewrite X. rewrite andb_false_r. reflexivity.
 - destruct (T k ltac:(lia)) as [D P]. assert (A:incomplete (fst(s k)) n=false) by (unfold incomplete;rewrite P;reflexivity). setoid_rewrite D. setoid_rewrite A. apply IH;[lia|intros;apply T;lia].
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let a:=bitSlice x 20 32.
Let f:=PipelineZicsrRegisters.field a.
Let h:=PipelineZicsrSample.cycle s (Prf.preg old i) j.
Let p:=Nat.pred j.
Let n:=RobPhysical.index old i.
Definition restored_pins:=let r:=sample s n j in
 match f with
 | Changing CsrPathAliasRead.MIP=>machine_ok env s r j
 | Changing CsrPathAliasRead.SIP=>sip_ok env s r j
 | _=>True end.
Definition registers:= if PipelineZicsrPlain.bypass env s j then True else
 if PipelineZicsrBypass.pending f then
   if flag (fst(s p)) 236994 then restored_pins else PipelineZicsrPulse.pins env s j
 else PipelineZicsrReadState.visible old f.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis O:PipelineZicsrRetire.operation env s j.
Hypothesis Y:PipelineZicsrPermit.normal env s j.
Lemma time:bitSlice x 7 12<>0 ->
 h=sample s n j /\ (0<h<j)%nat /\ run env s h j.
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
 destruct (GprLast.final _ _ _ _ _ L E IRQ Nam Del) as (u&b&w&z&U&Time&Clear&J&Rec&_).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P B U) as [<- <-].
 split;[|exact W].
 pose proof (proj1 J) as Z.
 pose proof (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E D) _ _ U) as Ord.
 pose proof (PipelineLsu.resolve init env s j i t m z L E N Nam U Ord ltac:(lia) Rec) as Lsu.
 destruct (proj2 J) as [Hit _].
 assert (A1:exists y,In y (ArbResults.results (fst(s z)) (Prf.preg old i))).
 { change (ArbResults.results (fst(s z)) (Prf.preg old i)<>[]) in Hit.
   destruct (ArbResults.results (fst(s z)) (Prf.preg old i)) as [|y ys];[contradiction|exists y;now left]. }
 destruct A1 as [y Hit1].
 destruct (WbRobExclusive.from_lane _ _ ArbIssue.lanes ArbExec.routes y Hit1) as (l&r&M&V&_).
 destruct (GprLastPath.integer_route _ _ _ _ Lsu M V) as [w0 Map].
 pose proof (proj1 (PipelineLastHit.same init env s j i t m w z w0 l r L E N Nam U Ord Time Clear J Rec Map V)) as Eq.
 transitivity z;[exact (PipelineZicsrSample.found _ _ _ _ J)|]. rewrite Eq. symmetry.
 refine (at_sample s n j w ltac:(lia) (proj1 Clear) _).
 exact (CsrPathPendingHold.blocked init env s j i t m w L E D Orig ltac:(lia) Clear).
Qed.
Lemma direct:PipelineZicsrPulse.registers env s j <-> registers.
Proof.
 unfold registers. destruct (flag (fst(s p)) 236994) eqn:R.
 2:{ unfold PipelineZicsrPulse.registers. fold old i x a f p. rewrite R. reflexivity. }
 rewrite <-(PipelineZicsrPulse.direct _ _ _ _ L N O Y),<-(PipelineZicsrReads.endpoint _ _ _ _ L N O Y).
 unfold PipelineZicsrEndpoints.registers. fold old i x a f h.
 destruct (PipelineZicsrPlain.bypass env s j) eqn:B;[reflexivity|].
 destruct (PipelineZicsrBypass.pending f) eqn:P;[|reflexivity].
 unfold PipelineZicsrPlain.bypass in B. apply orb_false_iff in B.
 destruct (time (proj1 (Z.eqb_neq _ _) (proj1 B))) as [Heq [J V]].
 rewrite <-(PipelineZicsrEndpoints.endpoints _ _ _ h j f (DutEdge.previous _ _ _ _ L) ltac:(lia) V).
 unfold restored_pins. rewrite <-Heq. destruct f as [c|[]| | ];try discriminate;reflexivity.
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
 rewrite (PipelineZicsrPulse.exact _ _ _ _ L N O Y).
 unfold PipelineZicsrPulse.result,result. fold old i x a.
 destruct (CsrPathRequest.write x) eqn:W.
 - destruct (PipelineZicsrTail.group a);[reflexivity|]. destruct ((a=?0x300)||(a=?0x100));[reflexivity|].
   destruct ((a=?0x344)||(a=?0x144));[rewrite direct|];reflexivity.
 - rewrite direct. reflexivity.
Qed.
End Step.
End PipelineZicsrTiming.
