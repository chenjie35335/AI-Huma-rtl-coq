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
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineLoadHeld HumaDutPrf HumaDutPipelineWriteConflict
 HumaDutStateNextProducer HumaDutExLoadReplay HumaDutWbRobEdge HumaDutWbRobTransition.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import HumaDutPipelineLoadReplay HumaDutPipelineLoadChannel HumaDutPipelineLoadPf
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState
 HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqAgAge HumaDutWbRobHistory HumaDutCsrPathIqLoadTag
 HumaDutCsrPathIqLoadSelect HumaDutCsrPathIqLoadPropagate HumaDutNpcDeepLdIqAgDest HumaDutExLoadQueue.
From Huma Require Import HumaDutExLoadTree HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadMux HumaDutReadZero.
Module PipelineLoadReturn.
Import WbRobRetained PipelineLoadChannel.
Section Report.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let a:=Prf.preg old i.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Lemma tag:a<>0 -> CsrPathIqLoadTag.destination data q=a.
Proof.
 intros NZ. destruct (PipelineLoadReplay.after _ _ _ _ L E N0 F I K _ _ T) as (Time&U&_).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (prefix _ _ _ _ k P ltac:(lia)) as Lj.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (WbRobRetained.slot_tag _ _ i H V I0) as Z0. change (a=recorded_tag (fst(s j)) n) in Z0.
 pose proof (proj1 (RobPort.coordinates _ _ V I0)) as J. fold old n in J.
 pose proof (proj1 (WbRobHistory.tags _ _ _ k j n P ltac:(lia) J U ltac:(congruence)) k ltac:(lia)) as Tag.
 rewrite <-Z0 in Tag. 
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Lj (proj1 (proj2 T))) as [Q Idx].
 unfold old,i in Idx. rewrite (proj1 (PipelineLoadPfDemand.required _ _ _ _ L E N F I K)) in Idx.
 pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ Lj (proj1 (proj2 T))) as Ret.
 fold data q in Q,Idx,Ret. 
 assert (Sent:NpcDeepLdAg.sent data q=true).
 { unfold NpcDeepLdResponse.returning,NpcDeepLdKeep.state in Ret.
   unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. rewrite !orb_true_iff,!Z.eqb_eq in Ret.
   rewrite andb_true_iff,!negb_true_iff,!Z.eqb_neq. lia. }
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 destruct (NpcDeepLdIqAgAge.origin _ _ _ k q n (prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros u l B;apply NA;lia) (proj1 Time) Q Sent Idx) as (v&t&W&Y&X&G).
 unfold data. rewrite <-Tag,<-G,(CsrPathIqLoadPropagate.propagated _ _ _ _ _ _ _ Lj Q W).
 destruct W as [_ [A [C [D _]]]].
 rewrite Z.mod_small by (apply (bitSlice_bounds 11 18)).
 rewrite (CsrPathIqLoadSelect.on_trace _ _ _ t _ (prefix _ _ _ _ t L ltac:(lia)) Q D).
 exact (NpcDeepLdIqAgDest.same _ _ _ t n q (prefix _ _ _ _ (S t) L ltac:(lia))
   ltac:(intros u l B;apply NA;lia) ltac:(lia) Q D X Y).
Qed.
Theorem writes:a<>0 -> live data q=true ->
 forall c e,In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 LoadLogic.flag data (ReadZero.id(ExLoadMux.ld c))=true -> port data q e ->
 StateNextProducer.mem_result data n a (ExLoadQueue.response data (snd e)).
Proof.
 intros NZ Y c e P W D.
 destruct (PipelineLoadReplay.after _ _ _ _ L E N0 F I K _ _ T) as (Time&U&R&_).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lj.
 destruct (R k ltac:(lia)) as [Run [G _]].
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Lj (proj1 (proj2 T))) as [Q Idx].
 unfold old,i in Idx. rewrite (proj1 (PipelineLoadPfDemand.required _ _ _ _ L E N F I K)) in Idx.
 exact (PipelineLoadChannel.result _ _ _ _ _ _ _ _ _ Lj Q P W D
   (WbRobCommit.running _ _ _ _ Lj Run) G (PipelineLoadPf.clean _ _ _ _ k b L E N F I K T)
   Y Idx (tag NZ) NZ).
Qed.
End Report.
End PipelineLoadReturn.
