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
Module PipelineTranslatedBranch.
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
Hypothesis Ft:NpcFetch.fetched st=true.
Hypothesis Al:word st 215646=0.
Theorem facts : NormalBank.common old st i (Sequential.fetch env s j i) /\
 (forall n,(17<=n<=23 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n).
Proof.
 pose proof (proj2 (PipelineBruBusyFault.clear _ _ _ _ L E N0 F I B) (conj Ft Al)) as NoTrap.
 assert (C:OrdinaryEntry.clear old st) by exact (conj F (conj I NoTrap)).
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T Arb].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as active.
 pose proof (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) as M.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L Slot E (SharedIssue.consistent _ _ _ _ i P (or_intror H))) as X.
 fold x in X. pose proof (proj1 B) as K. rewrite <-X in K.
 split.
 - destruct (Frame.at_edge _ _ _ _ L) as [d J].
   pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [U V].
   pose proof (RdStep.accepted d st old J active Arb U V) as Acc.
   pose proof (FrontRetired.active _ _ _ _ L E H) as R.
   refine (conj T (conj F (conj _ (conj _ (conj Arb (conj Acc M))))));
     rewrite <- (proj1 (FrontRetired.exact_word _ _ _ _ i P R));fold i;
     destruct K as [J0|[J0|J0]];rewrite J0;discriminate.
 - intros n [W|W].
   + pose proof (PipelineBranch.memory _ _ _ _ L E N T K) as Mem.
     destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) Mem) as [Ld Sq].
     assert (Classes:In n [17;19;20]%nat \/ In n [18;21;22;23]%nat) by (cbn;lia).
     destruct Classes as [Ports|Ports].
     * refine (LoadHistory.trace _ _ _ _ L _ n Ports). intro.
       destruct (LoadTrace.columns st i Slot) as [A1 [A2 A3]].
       change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
       rewrite <- A1, <- A2, <- A3, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
        (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
       exact (LdRefine.on_trace _ _ _ _ L E Arb (fun _=>Ld)).
     * pose proof (SqNormal.refine _ _ _ _ _ L Slot (proj2 (proj2 E)) T Sq) as U.
       exact (StoreBus.step _ _ _ _ L active (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) n Ports).
   + refine (PipelineNormal.registers _ _ _ _ L E N C n W _).
     destruct B as [[Br|[Jr|Ja]] V].
     * right;left;exact Br.
     * right;right;left;right. split;[exact Jr|]. rewrite Jr in V. exact (proj2 V eq_refl).
     * right;right;left;left;exact Ja.
Qed.
End Run.

Import PipelineBruBusyWitness.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let i:=Slots.slot (env (S k)).
Let x:=GprOriginMatch.insn (GprOrigin.source s k i).
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) (fst(s k)) i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S k).
Theorem classify :
 word (fst(s k)) 89879=0 -> IrqWinner.admits (fst(s k)) -> PipelineBranch.supported x ->
 NpcFetch.fetched (fst(s(S k)))=true -> PipelineWalk.fetch env s k i -> word (fst(s(S k))) 215646=0 ->
 ~KnownMismatch.seip env s k i ->
 PhysicalChecker.checked (fst(s(S k))) \/ ambiguity env s k i.
Proof.
 intros F I B Ft Wlk Al SE. destruct (decide s k i) as [Y|No];[right;exact (refine_collision _ _ _ _ L E N0 Y)|left].
 pose proof (proj2 (PipelineBruBusyFault.clear _ _ _ _ L E N0 F I B) (conj Ft Al)) as NoTrap.
 assert (C:OrdinaryEntry.clear (fst(s k)) (fst(s(S k)))) by exact (conj F (conj I NoTrap)).
 assert (M:StqFastTypeQNoA.rv32im s k) by (intros u v H;apply N0;lia).
 apply (PipelineFlow.checker _ _ _ _ L E). split.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P M)))) as X.
   fold x in X. rewrite <-X in B.
   apply (PipelineBruBusyRoute.history _ _ _ _ L E N0 C B).
   intros q u U t m A G b Op v V p n z W Pulse J. right.
   intros d D Sent Idx State Diff. apply No. exists t,m,u,q,b,p,n,z.
   pose proof (proj1 (PipelineFlow.entry _ _ _ _ L E C)) as T.
   pose proof (proj2 (PipelineBranch.classify _ _ _ _ L E M T (proj1 B))) as Ctrl.
   pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl U) as Q.
   fold i x. rewrite <-X. refine (conj A (conj (conj U (proj2 Q)) (conj G (conj Op (conj V (conj W (conj Pulse (conj J _)))))))).
   exists d. exact (conj D (conj Sent (conj Idx (conj State Diff)))).
 - split;[|exact (proj2 (KnownMismatch.seip_iff _ _ _ _) SE)].
   exact (PipelineBruBusyChecker.translated _ _ _ _ L E N0 B Wlk).
Qed.
End Step.
End PipelineTranslatedBranch.
