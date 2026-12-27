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
Module PipelineControl.
Import PipelineBranch.
Definition isolation s j i :=
 (NpcDeepLdBrControl.local s j \/ NpcDeepLdPolicy.local s j \/ NpcDeepLdFlow.local s j) \/ NpcDeepJointIsolation.partial s j (RobPhysical.index (fst(s j)) i).
Definition route env s j i :=
 let old:=fst(s j) in let st:=fst(s(S j)) in let x:=MatchReplay.dispatched s j i in
 StqFastTypeQNoA.rv32im s j /\ LdEnable.trap old=false /\ CsrIrq.arbitration old st /\
 word old 89879=0 /\ isolation s j i /\ NpcDeepVector.legal (x mod 128) /\
 (x mod 128<>111 -> NpcDeepRob.valid (NpcDeepRaw.classify (x mod 128)) x /\ operands env s j i st).
Definition link env s j i :=
 MatchReplay.dispatched s j i mod 128<>99 ->
 PipelineJump.value s j i (MatchReplay.dispatched s j i) \/ GprPacket.contract env s j i \/ GprDispatch.contract s j i \/ GprCommit.contract s j i.
Definition report env s j i :=
 route env s j i /\ link env s j i /\ FrontTranslation.memory env s j /\ CsrPathExact.required env s j i.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis R:route env s j i.
Lemma active : PhysicalGuard.active st.
Proof. exact (proj2 (EdgeRetire.active_iff _ _ _ _ L) E). Qed.
Lemma next : PhysicalEvent.passes st 24.
Proof.
 destruct R as (N&T&A&F&Iso&K&V).
 assert (D:NpcDeepRob.valid (NpcDeepRaw.classify (x mod 128)) x /\ operands env s j i st).
 { destruct (Z.eq_dec (x mod 128) 111) as [J|J].
   - exact (PipelineBranch.jal _ _ _ _ L E N T K J).
   - exact (V J). }
 refine (PipelineBranch.checker24 _ _ _ _ L E N T K A F _ (proj1 D) (proj2 D)).
 destruct Iso as [W|H];[|exact H].
 assert (H:NpcDeepLdFlow.local s j).
 { pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct W as [W|[W|W]];[|exact (NpcDeepLdPolicy.reduce _ _ _ _ P W)|exact W].
   exact (NpcDeepLdPolicy.reduce _ _ _ _ P
     (NpcDeepLdBrControl.reduce _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N) W)). }
 exact (proj1 (PipelineLoad.isolation _ _ _ _ i L N
   (NpcDeepLdFlow.controls _ _ _ _ (DutEdge.previous _ _ _ _ L) H) E
   (proj2 (PipelineBranch.classify _ _ _ _ L E N T K)))).
Qed.
Lemma main n : (17<=n<=24 \/ 62<=n<=70)%nat ->
 ((69<=n<=70)%nat -> link env s j i) -> PhysicalEvent.passes st n.
Proof.
 intros Range D. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 destruct R as (N&T&Arb&F&Iso&K&V).
 pose proof (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) as M.
 destruct Range as [W|W].
 - destruct (Nat.eq_dec n 24) as [->|J];[exact next|].
   pose proof (PipelineBranch.memory _ _ _ _ L E N T K) as Mem.
   destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) Mem) as [Ld Sq].
     assert (Classes:In n [17;19;20]%nat \/ In n [18;21;22;23]%nat) by (cbn;lia).
     destruct Classes as [P|P].
     * refine (LoadHistory.trace _ _ _ _ L _ n P). intro.
       destruct (LoadTrace.columns st i I) as [X [Y Z]].
       change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
       rewrite <- X, <- Y, <- Z, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
        (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
       exact (LdRefine.on_trace _ _ _ _ L E Arb (fun _=>Ld)).
     * pose proof (SqNormal.refine _ _ _ _ _ L I (proj2 (proj2 E)) T Sq) as U.
       exact (StoreBus.step _ _ _ _ L active (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) n P).


 - destruct (le_dec n 66) as [B|B];[exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia))|].
   destruct (Z.eq_dec (x mod 128) 99) as [Y|Y].
   + refine (PipelineNoWrite.checked _ _ _ _ L N _ n W). intros _. right.
     pose proof (DutEdge.previous _ _ _ _ L) as P.
     unfold x in Y. rewrite (GprOriginCommit.dispatched _ _ _ _ i L I E
       (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) in Y.
     exact Y.
   + assert (J:PipelineJump.legal x).
     { unfold PipelineJump.legal. fold x in K. destruct K as [Z|[Z|Z]];[contradiction| |now left].
       right. split;[exact Z|]. apply (proj2 (proj1 (V ltac:(fold x;lia)))).
       fold x. rewrite Z. reflexivity. }
     destruct (le_dec n 68) as [B0|B0].
     { refine (GprAddr.on_trace _ _ _ _ L n ltac:(lia) _). intro.
       destruct (PipelineJump.address _ _ _ _ L E N T Arb J) as [X Z].
       apply GprPositive.needs. exact (eq_trans X (eq_sym Z)). }
     refine (GprData.writeback _ _ _ _ L _ n ltac:(lia)).
     apply (proj1 (GprCommit.equivalent _ _ _ _ L active)).
     destruct (D ltac:(lia) Y) as [Val|[U|[U|U]]];[exact (PipelineJump.commit _ _ _ _ L E N T Arb J Val)| |exact (GprDispatch.reduce _ _ _ _ _ L I E U)|exact U].
     exact (GprPacket.reduce _ _ _ _ L E (fun _=>M) U).
Qed.
Theorem registers n : (62<=n<=70)%nat ->
 ((69<=n)%nat -> MatchReplay.dispatched s j i mod 128<>99 ->
   PipelineJump.value s j i x) ->
 PhysicalEvent.passes st n.
Proof.
 intros B H. refine (main n (or_intror B) _).
 intros U J. left. exact (H (proj1 U) J).
Qed.
Theorem checker : link env s j i -> FrontTranslation.memory env s j ->
 CsrPathExact.required env s j i -> PhysicalChecker.checked st.
Proof.
 intros W X C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct R as (N&T&A&F&_&K&_).
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as B.
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror B) X)))) as Tr.
 refine (NormalBank.checker _ _ _ _ L E _ (fun n Y=>main n Y (fun _=>W)) Tr
   (proj2 (CsrPathExact.bridge _ _ _ _ L E) C)).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [U V].
 pose proof (RdStep.accepted d st old H active A U V) as Acc.
 refine (conj T (conj F (conj _ (conj _ (conj A (conj Acc (proj1 (PipelineWidth.instruction _ _ _ _ L N E))))))));
 rewrite <- (proj1 (FrontRetired.exact_word _ _ _ _ _ P B)); fold i; destruct K as [K|[K|K]];rewrite K;discriminate.
Qed.
End Control.
End PipelineControl.
