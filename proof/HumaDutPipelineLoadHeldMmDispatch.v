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
From Huma Require Import HumaDutPipelineLoadHeldMmHazard HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmOldest HumaDutPipelineLoadHeldMmRemoved
 HumaDutNpcDeepLdIqActiveAge HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdWindow HumaDutNpcDeepLdAg.
Module PipelineLoadHeldMmDispatch.
Import PipelineLoadHeldMmLdq PipelineLoadHeldMmOldest PipelineLoadHeldMmRemoved.
Definition ordered (s:nat->IFF) w:=
 let st:=fst(s w) in let q:=idx st in
 oldest st q /\ exists o y, NpcDeepLdWindow.span s q w o /\ ExLoadAgHistory.paired s w q o y.
Theorem selected init env s w:DutTrace.legal init env s (S w) -> StqFastTypeQNoA.rv32im s (S w) ->
 (0<w)%nat -> flag (fst(s w)) 157114=true -> ordered s w.
Proof.
 intros L N P F.
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 split;[exact (PipelineLoadHeldMmOldest.selected _ _ H F)|].
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H F)) as Q.
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H F) as St.
 set (q:=idx (fst(s w))) in *.
 assert (Sent:NpcDeepLdAg.sent (fst(s w)) q=true).
 { unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in St. rewrite St. reflexivity. }
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as Na.
 pose proof (proj2 (NpcDeepLdIqLsuBack.guards _ _ _ _ L Na)) as Iso.
 pose proof (NpcDeepLdIqActiveAge.maintained _ _ _ _ _ L Na Iso Q) as Active.
 destruct (NpcDeepLdWindow.history _ _ _ _ _ M P Q (fun x I=>proj1 (Active x ltac:(lia))) (proj1 (andb_prop _ _ Sent))) as (o&Span).
 set (n:=LdOwnerRead.index (fst(s w)) q).
 assert (Ix:n=Z.of_nat (Z.to_nat n)) by (rewrite Z2Nat.id;[reflexivity|unfold n,LdOwnerRead.index;apply Z.mod_pos_bound;lia]).
 destruct (NpcDeepLdIqAgAge.origin _ _ _ _ _ _ L Na P Q Sent Ix) as (r&y&Pair&_).
 pose proof (proj1 Pair) as G. rewrite (NpcDeepLdWindow.recent _ _ _ _ Span) in G. inversion G;subst r.
 exists o,y. exact (conj Span Pair).
Qed.
Definition delayed (s:nat->IFF) a w:=
 let q:=idx (fst(s w)) in
 exists o y,(a<o<y)%nat /\ (y<w)%nat /\ LdOwnerUpdate.allocated (fst(s o)) q=true /\
 ExLoadAgUpdate.accepted (fst(s y)) q=true.
Lemma delay init env s v a w:DutTrace.legal init env s w -> (a<w)%nat ->
 removed s v a -> ordered s w -> 0<=idx (fst(s w))<64 ->
 (flag (fst(s a)) 89879=true \/ idx (fst(s v))=idx (fst(s w))) -> delayed s a w.
Proof.
 intros L P [_ [_ [_ Empty]]] [_ (o&y&Span&Pair)] Q D.
 set (q:=idx (fst(s w))) in *.
 destruct Span as [U [B [C E]]].
 assert (A:(a<o)%nat).
 { destruct (le_lt_dec o a) as [Le|Gt];[|exact Gt].
   assert (Present:NpcDeepLdWindow.present s q (S a)=true).
   { destruct (Nat.eq_dec o a) as [->|K];[exact B|exact (proj1 (E a ltac:(lia)))]. }
   destruct D as [F|Eq].
   - rewrite (NpcDeepLdFlush.clear _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) Q Present) in F. discriminate.
   - unfold NpcDeepLdWindow.present,NpcDeepLdState.busy in Present.
     unfold PipelineLoadHeldMmHazard.old,NpcDeepLdKeep.state in Empty. rewrite Eq in Empty.
     rewrite Empty in Present. discriminate. }
 destruct Pair as [_ [J [K [R _]]]]. exists o,y. split;[lia|exact (conj K (conj C R))].
Qed.
End PipelineLoadHeldMmDispatch.
