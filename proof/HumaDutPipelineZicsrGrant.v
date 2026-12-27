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
From Huma Require Import HumaDutPipelinePassiveBank HumaDutPipelineSeipSurvivor
 HumaDutPipelineSeipRegister HumaDutPipelineSeipKnownBus HumaDutPipelineSeipOff
 HumaDutCsrPathRequest HumaDutCsrPathField HumaDutCsrPathHead HumaDutCsrPathCommit.
From Huma Require Import HumaDutPipelineZicsrRead HumaDutPipelineFenceNext HumaDutPipelineFenceRvc
 HumaDutMatchFtqLogic HumaDutEpcTrace HumaDutRedirect HumaDutNpcRob HumaDutLdStep.
From Huma Require Import HumaDutCsrPathMarkAddress.
From Huma Require Import HumaDutPipelineZicsrAddress HumaDutPipelineZicsrProducer
 HumaDutCsrPathReadFamily HumaDutCsrNormalReadResult HumaDutCsrPathGpr HumaDutCsrPathDenied
 HumaDutCsrNormalImmediate HumaDutArbReplay HumaDutUValue HumaDutRobDonePhysical
 HumaDutPipelineSeipProgress.
From Huma Require Import HumaDutPipelineZicsrValue HumaDutPipelineSeipBundle HumaDutCsrPathBundle
 HumaDutCsrPathRoute HumaDutCsrPathBank HumaDutBankStep HumaDutBankPins HumaDutCsrNormalBank
 HumaDutCsrPathZicsr HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrPins HumaDutStatusRoute
 HumaDutCsrPathTerminal HumaDutCsrNormalRead HumaEmbed.
From Huma Require Import HumaDutPipelineZicsrWrite HumaDutCsrWrite HumaDutCsrPathBank.
From Huma Require Import HumaDutPipelineZicsrSerial HumaDutPipelineZicsrBanks
 HumaDutCsrNormalMisa HumaDutCsrNormalMisaValue HumaDutCsrPathPacket HumaDutCsrPathProgress
 HumaDutCsrNormalBuffer HumaDutPipelineSeipAddress HumaDutCsrPathLink.
Module PipelineZicsrGrant.
Lemma recent s k t:CsrNormalMisaValue.latest s k t ->
 CsrNormalMisa.value_at s k=word (fst(s t)) 323818.
Proof.
 induction k as [|k IH];intros (B&R&H&Y);[lia|]. cbn [CsrNormalMisa.value_at].
 destruct (Nat.eq_dec k t) as [->|D].
 - rewrite R,H. reflexivity.
 - destruct (Y k ltac:(lia)) as [X Z]. rewrite X,Z. apply IH.
   split;[lia|]. split;[exact R|]. split;[exact H|]. intros h T. apply Y;lia.
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis K:CsrPathRequest.candidate x=true.
Hypothesis A:In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.


Hypothesis W:CsrPathRequest.write x=true.
Hypothesis Width:CsrNormalImmediate.command x<>1 -> CsrNormalReadResult.rv32 st.
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.

Lemma width:CsrNormalReadResult.rv32 st -> CsrPathPacket.width s j.
Proof.
 intro V. unfold CsrNormalReadResult.rv32,st in V. intros t Q.
 rewrite (CsrNormalMisa.reference _ _ _ _ L Active),(recent _ _ _ Q) in V. exact V.
Qed.
Lemma operands:CsrPathBundle.operands env s j old x.
Proof.
 intros _ _ _. split;[|exact (fun D=>width (Width D))].
 intros _ R. left.
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as Src. fold i x in Src.
 destruct (PipelineSeipRegister.fresh _ _ _ _ L E N T
   (eq_trans (f_equal CsrPathRequest.candidate (eq_sym Src)) K)
   ltac:(fold i;rewrite <-Src;exact A)
   (eq_trans (f_equal CsrPathRequest.write (eq_sym Src)) W)) as [G Clear].
 destruct (CsrPathLink.live_grant _ _ _ _ L E G) as [_ [_ [V _]]].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Valid:CsrNormalBuffer.valid old=true).
 { unfold CsrPathRoute.grant in G. rewrite !andb_true_iff in G. exact (proj2 (proj2 G)). }
 destruct (CsrPathProgress.hazard _ _ _ _ P (CsrPathCommit.positive _ _ _ _ L E) Valid) as [U|U].
 - exact (PipelineZicsrSerial.provenance _ _ _ _ _ P (proj1 (proj2 E)) V U R
     (StqFastTypeQNoA.plain _ _ _ _ P N)).
 - exfalso. exact (Clear U).
Qed.
Theorem all : PipelineZicsrBanks.plain (bitSlice x 20 32) ->
 ((forall n,(26<=n<=61)%nat -> PhysicalEvent.passes st n) <-> PipelineZicsrSide.kept old (bitSlice x 20 32) /\ PipelineZicsrSide.special st (bitSlice x 20 32) /\ Seip.stable (env j) old).
Proof. exact (PipelineZicsrBanks.all _ _ _ _ L E N T Arb K A W operands). Qed.
End Trace.
End PipelineZicsrGrant.
