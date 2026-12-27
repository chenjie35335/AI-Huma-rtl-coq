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

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineBranch HumaDutPipelineNoWrite HumaDutPipelineLoad
 HumaDutPipelineWidth HumaDutNpcDeepJalRecOperands HumaDutNpcDeepLdControl HumaDutNpcDeepLdFlow
 HumaDutNpcDeepVector HumaDutNpcDeepRob HumaDutNpcDeepRaw HumaDutNpcDeepJointIsolation
 HumaDutStqFastTypeQNoA HumaDutGprDispatch HumaDutGprPacket HumaDutRdStep HumaDutRobDonePhysical
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrPathExact HumaDutIrqExact HumaDutSharedIssue.
From Huma Require Import HumaDutGprPositive HumaDutGprPositiveOp HumaDutGprPositivePins
 HumaDutResultRd HumaDutRdLookup HumaDutStqFastTypeRetire HumaDutExLoadReplay HumaDutUValue HumaDutUJump.
Module PipelineJump.
Definition value (s:nat->IFF) j i x :=
 bitSlice x 7 12<>0 -> ExLoadReplay.read s j i =
   (Capture.prior (fst(s j)) i pc pc_in + 4) mod 2^32.
Definition legal x := x mod 128=111 \/ (x mod 128=103 /\ LoadHistory.funct3 x=0).
Lemma enabled st : let x:=word st 209152 in legal x ->
 (103 =? UJump.code x) || (111 =? x mod 128) = true.
Proof.
 intros x [J|[J F]].
 - rewrite J,orb_true_r. reflexivity.
 - assert (K:LoadHistory.key x=UJump.code x) by exact (eq_sym (LoadHistory.canonical st)).
   rewrite <- K. unfold LoadHistory.key. rewrite F.
   assert (J0:LoadHistory.opcode x=103) by (unfold LoadHistory.opcode;rewrite bitSlice_alt by lia;unfold bitSlice';now rewrite Z.pow_0_r,Z.div_1_r).
   rewrite J0. reflexivity.
Qed.
Theorem address init env s j :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 let x:=MatchReplay.dispatched s j i in
 Priority.event (env j) (env(S j)) old i -> StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap old=false -> CsrIrq.arbitration old st ->
 (x mod 128=111 \/ (x mod 128=103 /\ LoadHistory.funct3 x=0)) ->
 GprCommit.destination old i=bitSlice x 7 12 /\
 GprAddr.rd st (FetchLine.instruction old i)=bitSlice x 7 12.
Proof.
 intros L old st i x E N T C O.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
       (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as D.
 fold x in D.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 unfold LdEnable.trap in T. apply orb_false_iff in T as [U V]. split.
 - rewrite D in O |- *. destruct j as [|j].
   { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F0 & _).
     discriminate (Retire.unique _ _ _ _ _ R F0). }
   unfold old in *. rewrite (GprPositive.destination _ _ _ _ i P I),F,U;[reflexivity|].
   unfold GprPositiveOp.writer,GprPositivePins.codes. cbn [In]. intuition congruence.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
   pose proof (RdStep.accepted d st old H A C U V) as Acc.
   pose proof (LdStep.irq d st H A) as Q. rewrite <- (proj1 C),U in Q.
   rewrite (proj2 C U) in V.
   assert (X:FetchLine.instruction (fst(s j)) i=x).
   { rewrite (Sequential.instruction _ _ _ _ _ P I). rewrite D. symmetry.
     exact (proj2 (PipelineWidth.instruction _ _ _ _ L N E)). }
   unfold old. rewrite X. unfold GprAddr.rd,ResultRd.trapped. rewrite Q,V,Acc.
   pose proof (LoadFetch.fetch _ _ _ _ L A) as G. fold st i in G. rewrite Acc in G.
   unfold st in G. rewrite (FetchLine.previous _ _ _ _ i L I),X in G.
   fold st in G. rewrite <- G in O |- *.
   rewrite (UJump.accepted d st H A
     (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto) Q)
     (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto) V)
     ltac:(unfold UJump.jump;tauto)),(enabled st O). reflexivity.
Qed.
Theorem commit init env s j :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 let x:=MatchReplay.dispatched s j i in
 Priority.event (env j) (env(S j)) old i -> StqFastTypeQNoA.rv32im s j ->
 LdEnable.trap old=false -> CsrIrq.arbitration old st ->
 legal x -> value s j i x -> GprCommit.contract s j i.
Proof.
 intros L old st i x E N T C O W.
 destruct (address _ _ _ _ L E N T C O) as [B R]. fold i x in B,R.
 unfold GprCommit.contract. cbv zeta. rewrite R. split;[exact B|]. intro NZ.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as A.
 pose proof (proj1 (FrontRetired.exact_word _ _ _ _ _ P A)) as D. fold i x in D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply orb_false_iff in T as [U V].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (RdStep.accepted d st old H Act C U V) as Acc.
 pose proof (LoadFetch.fetch _ _ _ _ L Act) as G. fold st i in G. rewrite Acc in G.
 unfold st in G. rewrite (FetchLine.previous _ _ _ _ i L I) in G.
 fold st in G. rewrite (Sequential.instruction _ _ _ _ i P I),<-D in G.
 assert (Y:(103 =? UJump.code x) || (111 =? x mod 128)=true).
 { rewrite <-G in O |- *. exact (enabled _ O). }
 rewrite (Sequential.instruction _ _ _ _ i P I),<-D,(W NZ).
 unfold UValue.write. rewrite Y. destruct O as [J|[J _]];rewrite J;reflexivity.
Qed.
End PipelineJump.
