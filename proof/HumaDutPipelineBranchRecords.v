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
From Huma Require Import HumaDutPipelineJump HumaDutGprPositive HumaDutNpcDeepLdPolicy HumaDutNpcDeepLdBrControl.
From Huma Require Import HumaDutOrdinaryEntry HumaDutPipelineFlow HumaDutPipelineDirect
 HumaDutPipelineNormal HumaDutPipelineBruBusyFault HumaDutIrqWinner.
From Huma Require Import HumaDutPipelineBruBusyWitness HumaDutPipelineBruBusyChecker
 HumaDutPipelineBruBusyRoute HumaDutPipelineWalk HumaDutKnownMismatch HumaDutNpcDeepRecord.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineZicsrWalk
 HumaDutPipelineWalkContract HumaDutWalkNextMode HumaDutPipelineConsumer.
Module PipelineBranchRecords.
Definition ready (env:nat->State) (s:nat->IFF) j :=
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 NpcFetch.fetched st=true /\ word st 215646=0 /\
 ~KnownMismatch.seip env s j i /\ WalkMode.records old st i.
Import PipelineBruBusyWitness.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis B:PipelineBranch.supported x.
Let Active:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let IRQ:=proj1 (proj1 (orb_false_iff _ _) (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I))).
Lemma clear : NpcFetch.fetched st=true -> word st 215646=0 -> OrdinaryEntry.clear old st.
Proof.
 intros Ft Al. exact (conj F (conj I (proj2 (PipelineBruBusyFault.clear _ _ _ _ L E N0 F I B) (conj Ft Al)))).
Qed.
Lemma necessary : PhysicalChecker.checked st -> ready env s j.
Proof.
 intro X. destruct (PipelineBruBusyFault.necessary _ _ _ _ L E N0 F I B X) as [Ft Al].
 destruct (PipelineTranslatedBranch.facts _ _ _ _ L E N0 F I B Ft Al) as [Common _].
 pose proof (proj2 (PipelineFlow.entry _ _ _ _ L E (clear Ft Al))) as Arb.
 assert (All:forall n,(n<71)%nat -> PhysicalEvent.passes st n).
 { unfold PhysicalChecker.checked in X. apply Forall_concat in X.
   intros n R. exact (proj1 (Forall_nth _ _) X n [] R). }
 refine (conj Ft (conj Al (conj _ _))).
 - exact (proj1 (KnownMismatch.seip_iff _ _ _ _)
    (proj1 (proj1 (CsrPathExact.masks _ _ _ _ L E Common)) (All 37%nat ltac:(lia)))).
 - exact (proj1 (PipelineZicsrWalk.bridge _ _ _ _ L E Arb IRQ)
    (PipelineWalkContract.reverse _ _ _ _ L Active (fun n R=>All n ltac:(lia)))).
Qed.
Lemma next : OrdinaryEntry.clear old st -> ~collision s j i -> PhysicalEvent.passes st 24.
Proof.
 intros C No. apply (PipelineFlow.next _ _ _ _ L E).
 pose proof B as K.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X.
   fold x in X. rewrite <-X in K.
   apply (PipelineBruBusyRoute.history _ _ _ _ L E N0 C K).
   intros q u U t m A G b Op v V p n z W Pulse J. right.
   intros d D Sent Idx State Diff. apply No. exists t,m,u,q,b,p,n,z.
   pose proof (proj1 (PipelineFlow.entry _ _ _ _ L E C)) as T.
   pose proof (proj2 (PipelineBranch.classify _ _ _ _ L E N T (proj1 K))) as Ctrl.
   pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl U) as Q.
   fold i x. rewrite <-X. refine (conj A (conj (conj U (proj2 Q)) (conj G (conj Op (conj V (conj W (conj Pulse (conj J _)))))))).
   exists d. exact (conj D (conj Sent (conj Idx (conj State Diff)))).
Qed.
Lemma sufficient : ready env s j -> PhysicalEvent.passes st 24 -> PhysicalChecker.checked st.
Proof.
 intros (Ft&Al&SE&Rec) Next.
 destruct (PipelineTranslatedBranch.facts _ _ _ _ L E N0 F I B Ft Al) as [Common Ports].
 pose proof (proj2 (PipelineFlow.entry _ _ _ _ L E (clear Ft Al))) as Arb.
 apply PhysicalChecker.collect. intros n R.
 destruct (lt_dec n 2) as [P|P];[exact (NormalBank.parcels _ _ _ _ L Common n P)|].
 destruct (lt_dec n 12) as [W|W].
 - exact (WalkMode.on_event _ _ _ _ L E Arb (fun _=>Rec) n ltac:(lia)).
 - refine (NormalBank.priority_range _ _ _ _ L E Common _ n ltac:(lia)
     (fun _=>proj2 (CsrPathExact.bridge _ _ _ _ L E) (proj2 (KnownMismatch.seip_iff _ _ _ _) SE))).
   intros m Rm. destruct (Nat.eq_dec m 24) as [->|D];[exact Next|apply Ports;lia].
Qed.
Theorem exact_check : PhysicalChecker.checked st <-> ready env s j /\ PhysicalEvent.passes st 24.
Proof.
 split.
 - intro X. split;[exact (necessary X)|].
   unfold PhysicalChecker.checked in X. apply Forall_concat in X.
   exact (proj1 (Forall_nth _ _) X 24%nat [] ltac:(change (24<71)%nat;lia)).
 - intros [Q D]. exact (sufficient Q D).
Qed.
Theorem classify : (PhysicalChecker.checked st <-> ready env s j) \/
 PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j.
Proof.
 destruct (decide s j i) as [Y|No].
 - right. exact (PipelineConsumer.control _ _ _ _ L N0 (refine_collision _ _ _ _ L E N0 Y)).
 - left. split;[exact necessary|]. intro Q. exact (sufficient Q (next (clear (proj1 Q) (proj1 (proj2 Q))) No)).
Qed.
End Run.
End PipelineBranchRecords.
