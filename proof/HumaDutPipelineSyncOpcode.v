From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepFault HumaDutPipelineTrapBackReduced
 HumaDutStqFastTypePf HumaDutRobFlags HumaDutDest HumaDutCsrPathCommit HumaDutStqProtocol HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineSyncFetch HumaDutPipelineSyncPfRob HumaDutPipelineLoadBareFinal
 HumaDutPipelineStqDirect HumaDutPipelineTrapStepRecords HumaDutStqStaMode HumaDutPipelineWalk
 HumaDutPtwNextLineRecords HumaDutPipelineDirect.
From Huma Require Import HumaDutPipelineDrobLast HumaDutPipelineDrobStaAge HumaDutPipelineDrobLdAge HumaDutPipelineLoadBarePort
 HumaDutPipelineLoadPfFlags HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutWbRobRetained HumaDutReadZero HumaDutWalkNext.
From Huma Require Import HumaDutPipelineSyncSideRob HumaDutPipelineSyncSideFold HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepLdWindow HumaDutStqFastTypeQIssue HumaDutStqFastTypeQOrigin HumaDutStqFastTypeAmoCause HumaDutStqFastTypeQOpClass HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRing HumaDutStqFastTypeQREdge HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQBPayload HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutPipelineSyncLr.
Module PipelineSyncOpcode.
Import StqFastTypeQOrigin.
Lemma replay init env s j n t m:
 DutTrace.legal init env s j -> WbRobGeneration.origin env s j n t m ->
 GprOrigin.replay s j n=word (fst(s t)) (MatchDecodeBus.in_key m).
Proof.
 intros L O. destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (T&B&_).
 destruct O as [[_ [U R]] A].
 induction T as [|k T IH].
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (WbRobEnqueue.selected _ _ _ _ H B A) as [X Y].
   cbn [GprOrigin.replay]. unfold GprOrigin.packet_at.
   rewrite (WbRobCommit.running _ _ _ _ P (proj1 (U (S t) ltac:(lia)))),X,Y. reflexivity.
 - destruct k as [|k];[lia|].
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   cbn [GprOrigin.replay]. rewrite (WbRobCommit.running _ _ _ _ P (proj1 (U (S k) ltac:(lia)))),(R (S k) ltac:(lia)).
   apply IH;[exact P|intros;apply U;lia|intros a D;apply R;lia].
Qed.
Lemma row init env s j n t m:
 DutTrace.legal init env s j -> WbRobGeneration.origin env s j n t m ->
 forall k,(S t<k<=j)%nat -> StqFastTypeQRing.row (fst(s k)) n=kind (fst(s(S t))) m.
Proof.
 intros L [[T [C U]] [A X]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S (S t)) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 pose proof (proj1 (proj2 (proj2 (C (S t) ltac:(lia))))) as Bound.
 destruct (C (S t) ltac:(lia)) as [R [G _]].
 pose proof (proj2 (StqFastTypeQREdge.step _ _ _ _ P R G) m A) as W.
 destruct (RobEnqueue.position _ _ H m A) as [J Z0]. unfold RobEnqueue.target in Z0.
 unfold StqFastTypeQRing.idx in W. rewrite <-Z0,X,Nat2Z.id in W.
 intros k [K Y]. induction K as [|k K IH];[exact W|].
 rewrite (StqFastTypeQREdge.next _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) (proj1 (C k ltac:(lia))) Bound),
  (U k ltac:(lia)). apply IH;lia.
Qed.
Lemma faults init env s j n t m (ld:bool):
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n t m ->
 ~(if ld then kind (fst(s(S t))) m=5 \/ kind (fst(s(S t))) m=18 else kind (fst(s(S t))) m=6) ->
 PipelineSyncSideFold.clean ld (fst(s j)) n.
Proof.
 intros P NA O Kd.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 refine (PipelineSyncSideRob.window ld _ _ _ _ _ _ _ P NA O _ _).
 - intros k K -> b B0 _ A. destruct (PipelineLoadPfFlags.fault _ _) eqn:F;[|reflexivity].
   destruct (PipelineLoadBarePort.witness _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) B0 A F)
       as (q&Q&U&X&H).
   pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ P NA O K Q U X) as W.
   destruct (NpcDeepLoadTlbClass.owned _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia))
     Q (NpcDeepLdWindow.recent _ _ _ _ W) X) as (r&T&Y).
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia))) as [d D].
   rewrite (WbRobEnqueue.same _ _ _ _ _ D T (proj2 O)) in Y. contradiction.
 - intros k K -> C.
   destruct (PipelineStqDirect.witness _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) ltac:(lia) B C)
     as (q&Q&Z&A&F).
   destruct (NpcDeepTagUnited.shared _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA)) as (D&C0&_).
   pose proof (proj1 (proj1 (proj2 (proj1 O)) k ltac:(lia))) as R.
   destruct (proj2 (StqFastTypeQRProof.maintained _ _ _ _ P D NA C0) k ltac:(lia) R q Q A)
     as (x&_&Req&Addr&_).
   unfold StqFastTypeQRing.store,StqFastTypeQRing.idx in Req. rewrite <-Addr,Z,Nat2Z.id in Req.
   rewrite (row _ _ _ _ _ _ _ P O k ltac:(lia)), Z.eqb_eq in Req. contradiction.
Qed.
Theorem encoded init env s j (ld:bool):
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let old:=fst (s j) in let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env(S j)) old i -> CsrIrq.synchronous old=true ->
 word old 89888=(if ld then 32 else 16) ->
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 if ld then x mod 128=3 \/ (x mod 128=47 /\ bitSlice x 27 32=2) else x mod 128=35.
Proof.
 intros L N old i E Y Tg x.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 destruct (WbRobGeneration.source _ _ _ _ _ P (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i))) as (t&m&O).
 set (n:=RobPhysical.index old i) in *.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (Time&B&_).
 assert (K:if ld then kind (fst(s(S t))) m=5 \/ kind (fst(s(S t))) m=18 else kind (fst(s(S t))) m=6).
 { apply Decidable.dec_not_not;[destruct ld;unfold Decidable.decidable;lia|].
   intro C. pose proof (faults _ _ _ _ _ _ _ ld P NA O C) as F.
   unfold n,i in F. rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y) in F.
   exact (PipelineSyncSideRob.excluded ld _ _ _ _ P ltac:(lia) F Tg). }
 unfold x,GprOrigin.source. rewrite (replay _ _ _ _ _ _ _ P O).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) P ltac:(lia)) as Lt.
 pose proof (proj1 (proj1 (proj2 O))) as I.
 destruct ld;[destruct K as [K|K]|].
 - left. rewrite (StqFastTypeQIssue.rename _ _ _ _ _ Lt I) in K.
   pose proof (proj2 (StqFastTypeReplay.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lt) I)) as X.
   rewrite K,Z.eqb_refl in X. exact (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ (eq_sym X)))).
 - right. exact (conj (StqFastTypeQNoA.atom _ _ _ _ _ Lt I K) (PipelineSyncLr.funct _ _ _ _ t m P NA ltac:(lia) (proj1 (proj2 O)) K)).
 - exact (StqFastTypeQIssue.opcode _ _ _ _ _ Lt I K).
Qed.
End PipelineSyncOpcode.
