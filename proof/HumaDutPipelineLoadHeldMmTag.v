From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmControl HumaDutPipelineLoadHeldMmIndex HumaDutPipelineLoadHeldMmAg.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutEdge HumaDutLdOwnerUpdate HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmWait.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutPipelineLoadHeldMmRace.
From Huma Require Import HumaDutPipelineLoadHeldMmCollision HumaDutPipelineLoadHeldMmStop.
From Huma Require Import HumaDutPipelineLoadHeldMmAborted HumaDutPipelineLoadHeldMmBefore HumaDutPipelineLoadHeldMmResident HumaDutPipelineLoadHeldMmTimeout HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldMmDead HumaDutNpcDeepLdGate.
From Huma Require Import HumaDutPipelineLoadHeldMmHold HumaDutNpcDeepLdCut.
From Huma Require Import HumaDutPipelineLoadHeldMmRunning HumaDutPipelineLoadHeldMmLive HumaDutPipelineLoadHeldMmReuse.
From Huma Require Import HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmHazard HumaDutNpcDeepLdCutPins HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmRemoved HumaDutNpcDeepLdProtect HumaDutPipelineWakeMulMask HumaDutStqFastTypeQBClear.
Module PipelineLoadHeldMmTag.
Import PipelineLoadHeldMmUnc PipelineLoadHeldMmLdq PipelineLoadHeldMmUncRoute PipelineLoadHeldMmRunning PipelineLoadHeldMmHazard PipelineLoadHeldMmRemoved.
Local Opaque NpcDeepLdGate.route NpcDeepLdCutPins.route.
Definition tagged (s:nat->IFF) v a:=
 let b:=word (fst(s a)) 236989 in
 flag (fst(s a)) 236994=true /\ 0<=b<32 /\
 (forall t,(v<=t<=a)%nat -> Z.testbit (NpcDeepLdCut.bits (fst(s t)) (old s v)) b=true) /\
 (forall t,(v<=t<a)%nat -> StqFastTypeQBClear.cleared (fst(s t)) b=false).
Lemma mask init env s r v:
 DutTrace.legal init env s (S(S r)) -> StqFastTypeQNoA.rv32im s (S(S r)) ->
 (0<r)%nat -> fires (fst(s r)) -> last s r v ->
 MatchDecodeBus.powered (env r)=true -> flag (fst(s(S r))) 268369=false ->
 active (fst(s(S r))) (old s v) -> hazard (fst(s(S r))) (old s v) -> flag (fst(s(S r))) 89879=true \/ tagged s v (S r).
Proof.
 intros L N P F J Pow No Live Danger.
 pose proof (DutEdge.previous _ _ _ _ L) as M. pose proof (DutEdge.previous _ _ _ _ M) as K.
 pose proof (PipelineLoadHeldMmSame.positive _ _ _ _ _ K P F J) as V.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v K (proj1 J))) as [d H].
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H (proj1 (proj2 J))) as X.
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H (proj1 (proj2 J)))) as Q.
 set (q:=old s v) in *. change (0<=q<64) in Q. change (NpcDeepLdKeep.state (fst(s v)) q=7) in X.
 assert (Win:forall a,(v<a<S(S r))%nat ->
 MatchDecodeBus.powered (env (a-1)%nat)=true /\ flag (fst(s a)) 268369=false).
 { intros a T. destruct (Nat.eq_dec a (S r)) as [->|D].
   - replace (S r-1)%nat with r by lia. exact (conj Pow No).
   - exact (PipelineLoadHeldMmBefore.before _ _ _ _ _ K F J a ltac:(lia)). }
 pose proof (PipelineLoadHeldMmResident.resident _ _ _ _ _ _ L N Q V X Win) as Y.
 destruct (PipelineLoadHeldMmReuse.first (fun a=>NpcDeepLdFlush.killed (fst(s a)) q) v (S r)) as [(a&B&Z&C)|G].
 - destruct (Y a ltac:(lia) C) as [W A].
   rewrite (PipelineLoadHeldMmLive.range _ _ _ _ _ a q K F J eq_refl ltac:(lia) Q W (A a ltac:(lia))) in Z. discriminate.
 - destruct (Y (S r) ltac:(destruct J;lia) G) as [W A].
   destruct (Frame.at_edge _ _ _ _ M) as [e O].
   pose proof (explain _ _ _ O Q Danger) as Reason.
   destruct Reason as [Z|[Z Diff]];[left;exact Z|right].
   set (b:=word (fst(s(S r))) 236989).
   assert (Bound:0<=b<32) by (exact (proj1 (PhysicalPc.get _ _ O 236989 5 849 1017 ltac:(vm_compute;auto)))).
   assert (Hit:Z.testbit (NpcDeepLdCut.bits (fst(s(S r))) q) b=true).
   { destruct (Z.testbit _ b) eqn:E;[reflexivity|].
     exfalso. apply Diff. refine (PipelineWakeMulMask.mask _ _ _ O _ Z).
     intros i I D Eq B0. subst i. unfold b in E. rewrite E in B0. discriminate. }
   assert (Prev:forall t,(v<=t<S r)%nat ->
     Z.testbit (NpcDeepLdCut.bits (fst(s(S t))) q) b=true ->
     Z.testbit (NpcDeepLdCut.bits (fst(s t)) q) b=true /\ StqFastTypeQBClear.cleared (fst(s t)) b=false).
   { intros t U. pose proof (WbRobRetained.prefix _ _ _ _ (S t) M ltac:(lia)) as Lt.
     destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lt)) as [g Ht].
     pose proof (proj1 (Y t ltac:(lia) ltac:(intros;apply G;lia))) as St.
     assert (Bt:NpcDeepLdState.busy (fst(s t)) q=true).
     { unfold NpcDeepLdState.busy. rewrite negb_true_iff,Z.eqb_neq.
       change (NpcDeepLdKeep.state (fst(s t)) q<>0). unfold PipelineLoadHeldMmResident.waiting in St. lia. }
     rewrite (NpcDeepLdCut.step _ _ _ _ _ Lt Q),(A t ltac:(lia)),(NpcDeepLdProtect.prune _ _ Ht _ _ Q Bound Bt).
     rewrite andb_true_iff,negb_true_iff. trivial. }
   assert (All:forall t,(v<=t<=S r)%nat -> Z.testbit (NpcDeepLdCut.bits (fst(s t)) q) b=true).
   { intros t U. remember (S r-t)%nat as n. revert t U Heqn. induction n as [|n IH];intros t U E.
     - replace t with (S r) by lia. exact Hit.
     - apply (proj1 (Prev t ltac:(lia) (IH (S t) ltac:(lia) ltac:(lia)))). }
   split;[exact Z|split;[exact Bound|split;[exact All|]]].
   intros t U. exact (proj2 (Prev t U (All (S t) ltac:(lia)))).
Qed.
End PipelineLoadHeldMmTag.
