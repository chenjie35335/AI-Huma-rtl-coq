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
From Huma Require Import HumaDutPipelineZicsrGrant HumaDutCsrPathSource HumaDutCsrPathRs1 HumaDutCsrNormalSlotHistory.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrNormalSlotGate HumaDutStqDataTag
 HumaDutStqDataForward.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathSource HumaDutCsrPathCommit HumaDutCsrNormalMisaLink.
Import CsrPathSource.
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrNormalBank HumaDutCsrNormalPins.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRoute.
Import CsrPathRoute.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathBank HumaDutCsrPathWindow HumaDutCsrPathRequest
 HumaDutCsrPathHead HumaDutTransactions.

From Huma Require Import HumaDutCsrPathLink HumaDutCsrPathAllocation.
From Huma Require Import HumaDutCsrPathClassHistory HumaDutCsrPathSerialLive HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrPathHandoff HumaDutCsrPathRowCsr HumaDutCsrNormalHistory.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqZeroRetire.
From Huma Require Import HumaDutCsrPathIqByAccount HumaDutCsrPathIqByRetire.
From Huma Require Import HumaDutCsrPathIqVersionCsr.
From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotHistory HumaDutMatchRead.
From Huma Require Import HumaDutCsrNormalMisaValue HumaDutCsrNormalBitMatch HumaDutCsrNormalData HumaDutCsrNormalPort HumaDutCsrPathZicsr HumaDutPipelineZicsrResult.
Module PipelineZicsrRaw.
Definition result old:=CsrNormalBitMatch.drive (CsrNormalPort.ctrl old) (CsrNormalPort.operand old) 0.
Import CsrPathRequest CsrPathLink.
(* This version of CsrPathBundle.source omits the address filter.
   The physical CSR issue packet and source register are common to all writes. *)
Definition operands env s k old x :=
 write x=true -> candidate x=true -> 
 ((4<=?LoadHistory.funct3 x)=false -> bitSlice x 15 20<>0 ->
    (CsrPathIqVersionCsr.provenance env s k old x \/
     CsrPathHandoff.accountable s (cycle s k) k old x \/
     let t:=fst(s (cycle s k)) in
     CsrPathPrf.skip t=false /\ StqDataForward.fast t (CsrPathPrf.tag t)=true /\
     CsrPathSource.coherent s (cycle s k) (CsrPathRs1.version old k O x))).
Lemma source start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false -> (i<8)%nat ->
 let x:=instruction s k old i in CsrPathAllocation.routed s k old i x ->
 complete s k old i x -> CsrPathSerialLive.clean s k old i -> sound s k old i x -> operands env s k old x -> write x=true -> candidate x=true -> (4<=?LoadHistory.funct3 x)=false -> CsrPathSource.coherent s (cycle s k) (CsrPathRs1.version old k i x).
Proof.
 intros L old E Trap I x Routed D Clean Q U W T. pose proof (U W T) as B.
 intro G. destruct (D T W) as [K (h&Y&R)].
 pose proof (proj1 (CsrPathHead.event _ _ _ _ _ L I E K)) as Lane. subst i.
 destruct (Q K h (conj Y (or_intror R))) as (_&_&F).
 pose proof (DutEdge.previous _ _ _ _ L) as A.
 pose proof (CsrPathWindow.persist _ _ _ _ _ A Y (eq_trans (CsrPathLink.issue _ _ _ _ _ _ A Y F) W)) as V.
 destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Zero|Nonzero].
 { exact (CsrPathIqZeroRetire.coherent _ _ _ _ _ L E K (proj2 (Routed K)) V Zero). }
 destruct (CsrPathWindow.latest _ _ _ _ A ltac:(pose proof (proj1 Y);lia) V) as [Last Issue].
 assert (B':CsrPathHandoff.accountable s (cycle s k) k old x \/ CsrPathSource.coherent s (cycle s k) (CsrPathRs1.version old k O x)).
 { destruct (B G Nonzero) as [New|[Base|(_&_&Fast)]];[|exact (or_introl Base)|exact (or_intror Fast)].
   left. pose proof (CsrPathIqVersionCsr.account _ _ _ _ x A (proj1 (proj2 E)) Last (Clean K V) Nonzero E New) as Ver.
   refine (CsrPathIqByAccount.resolve _ _ _ _ _ _ _ A _ Ver).
   exact (CsrPathIqByRetire.read _ _ _ _ _ _ L E Trap K (conj Last (or_introl (conj eq_refl Issue))) T (proj2 (Routed K))). }
 destruct B' as [B'|B'];[|exact B'].
 set (u:=CsrNormalHistory.last s k) in *.
 pose proof (proj1 (CsrPathRowCsr.launched _ _ _ _ _ A Last)) as J.
 destruct Last as (Ub&Run&Keep).
 pose proof (StqDataTag.prefix _ _ _ _ u A ltac:(lia)) as L0.
 destruct (Frame.at_edge _ _ _ _ L0) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H Run) as Z.
 refine (CsrPathHandoff.coherent _ _ _ _ _ _ _ A _ _ B').
 - change (0<last_load s u<Nat.pred k)%nat. lia.
 - intros q Iq. change (last_load s u<=q<k)%nat in Iq.
   destruct (Nat.lt_ge_cases q u).
   + exact (proj2 (proj2 (CsrPathSerialLive.recent _ _ _ _ L0 Z q ltac:(lia)))).
   + specialize (Keep q ltac:(lia)). apply andb_true_iff in Keep. exact (proj1 Keep).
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
Let M:=fun _:CsrIrq.taken old=false => proj1 (PipelineWidth.instruction _ _ _ _ L N E).
Let Active:=StoreRetirement.active _ _ _ _ L E.

Lemma inputs:operands env s j old x.
Proof.
 intros _ _.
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

Lemma grant_live : CsrPathRoute.grant old i=true.
Proof.
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as Src. fold i x in Src.
 refine (proj1 (PipelineSeipRegister.fresh _ _ _ _ L E N T _ _ _));fold i;rewrite <-Src;assumption.
Qed.
Lemma linked : CsrPathSource.linked s j old i /\ word old 235494=bitSlice x 20 32.
Proof.
 pose proof (PipelineSeipBundle.handshake _ _ _ _ L E N T) as H.
 pose proof (PipelineZicsrRead.source _ _ _ _ L E N) as Src. fold i x in Src. fold old i in H.
 rewrite <-Src,K,W in H. pose proof (proj2 H grant_live) as P.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as U. fold old i x in U. rewrite <-U in P.
 destruct (CsrPathProgress.replay _ _ _ _ _ L E T (CsrPathBundle.delivery _ _ _ _ _ L E T P)) as [D Y].
 pose proof (CsrPathClassHistory.routed _ _ _ _ _ L E (CsrPathSerialLive.issue _ _ _ _ _ L E Y)) as R.
 pose proof (CsrPathAllocation.sound _ _ _ _ _ L E T R) as Q.
 pose proof (source _ _ _ _ _ L E T (proj1 (Slots.on_trace _ _ _ _ L)) R D Y Q) as V.
 fold old i in V. rewrite U in V. specialize (V inputs W K).
 destruct (CsrPathLink.live_grant _ _ _ _ L E grant_live) as (Kind&_&B&Issue).
 destruct (Q Kind _ (conj B (or_introl (conj eq_refl Issue)))) as (_&Tag&Cmd&Imm&Use&Addr).
 split.
 2:{ fold old i in Addr. rewrite U in Addr.
     exact (eq_trans (eq_sym (CsrPathRoute.issued _ _ _ _ L E grant_live)) Addr). }
 fold old i in Cmd,Imm,Use. rewrite U in Cmd,Imm,Use.
 split;[exact Tag|]. right. change (CsrNormalIssue.rob (CsrNormalSlotHistory.source s j)=MatchRead.robid old i) in Tag.
 rewrite Tag. change (CsrPathSource.packet s j old i (instruction s j old i)). rewrite U.
 split;[exact Cmd|]. split;[exact Use|].
 change (if 4<=?LoadHistory.funct3 x then CsrNormalIssue.imm (src s (CsrNormalHistory.last s j))=bitSlice x 15 20
     else CsrPathSource.coherent s (cycle s j) (CsrPathRs1.version old j i x)).
 destruct (4<=?LoadHistory.funct3 x) eqn:F;[exact Imm|exact (V eq_refl)].
Qed.
Lemma both a: BankRef.enabled st a=(bitSlice x 20 32=?a) /\ CsrReadonly.write old a=(bitSlice x 20 32=?a).
Proof.
 pose proof (CsrPathLink.observed_request _ _ _ _ L E Arb M T) as R.
 pose proof (PipelineZicsrValue.related _ _ _ _ L E N) as U.
 pose proof (proj2 (PipelineZicsrResult.decoded _ _ _ _ L E N T Arb K)) as D.
 pose proof (CsrPathRoute.dut _ _ _ _ L E a) as J.
 pose proof (proj2 (CsrPathExact.terminal_iff _ _ _ _ L E)
  (proj2 (proj2 (PipelineZicsrRead.single _ _ _ _ L E N T K A)))) as Last.
 fold old st i x in R,U,D,J,Last.
 rewrite Last,grant_live,(proj2 linked),!andb_true_l in J.
 rewrite U,K,W in R. split;[rewrite CsrPathRoute.select,D,R;reflexivity|exact J].
Qed.
Lemma modify : bitSlice (word st 232775) 30 32=2 -> CsrNormalData.modify st=result old.
Proof.
 intro Wide. destruct (both (bitSlice x 20 32)) as [V B]. rewrite Z.eqb_refl in V,B.
 pose proof (CsrPathSource.correspondence _ _ _ _ L E Arb M _ B V (proj1 linked)) as Q.
 destruct (CsrPathZicsr.operands _ _ _ _ L Active Arb M Q _ B V) as [Y Z].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st old in Y,Z.
 unfold result. rewrite CsrNormalBitMatch.computed,Y,Z,(CsrNormalMisaValue.inactive d st H Wide). reflexivity.
Qed.
End Trace.
End PipelineZicsrRaw.
