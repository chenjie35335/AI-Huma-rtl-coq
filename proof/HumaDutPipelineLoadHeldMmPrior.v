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
From Huma Require Import HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutNpcDeepLdBrLive HumaDutNpcDeepLdBrPush HumaDutNpcDeepTagMarked HumaDutNpcDeepLdProtect
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineLoadHeldMmGeneration HumaDutPipelineLoadHeldMmSeniority
 HumaDutPipelineLoadHeldMmTag HumaDutPipelineLoadHeldMmDispatch HumaDutPipelineLoadHeldMmGapTime
 HumaDutExLoadAgHistory HumaDutLdOwnerHistory.
Module PipelineLoadHeldMmPrior.
Import PipelineLoadHeldMmLdq NpcDeepLdWindow WbRobRetained PipelineLoadHeldMmDispatch.
Definition prior (s:nat->IFF) v a w:=
 exists k o, (o<=k)%nat /\ span s (idx (fst(s v))) a k /\ span s (idx (fst(s w))) w o.
Lemma first init env s v a w:DutTrace.legal init env s (S w) -> StqFastTypeQNoA.rv32im s (S w) ->
 (v<a<w /\ w<=a+4)%nat ->
 flag (fst(s v)) 157114=true -> flag (fst(s w)) 157114=true ->
 PipelineLoadHeldMmRemoved.removed s v a -> PipelineLoadHeldMmTag.tagged s v a -> ordered s w ->
 prior s v a w.
Proof.
 intros L N T F G [_ [_ [Wait _]]] [Mist [B [Hit _]]] [_ (o0&y&Span&Pair)].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (Frame.at_edge _ _ _ _ M) as [d H].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ v M ltac:(lia))) as [e E].
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ E F)) as Q.
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ H G)) as R.
 pose proof (PipelineLoadHeldMmWait.waiting _ _ H G) as St.
 set (q:=idx (fst(s v))) in *. set (r:=idx (fst(s w))) in *.
 assert (A:present s q a=true).
 { unfold present,NpcDeepLdState.busy. change (PipelineLoadHeldMmResident.waiting (fst(s a)) q) in Wait.
   unfold PipelineLoadHeldMmResident.waiting,NpcDeepLdKeep.state in Wait. destruct Wait as [Y|Y];rewrite Y;reflexivity. }
 assert (W:present s r w=true).
 { unfold present,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in St. rewrite St. reflexivity. }
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as Na.
 pose proof (prefix _ _ _ _ (S a) L ltac:(lia)) as La.
 assert (Nx:StqFastTypeQPlain.no_atomic s (S a)) by (intros z m Z;apply Na;lia).
 destruct (PipelineLoadHeldMmGeneration.generation _ _ _ _ _ La Nx ltac:(lia) Q A) as (k&n&i&Time&Old&Br&Code).
 destruct (PipelineLoadHeldMmGeneration.generation _ _ _ _ _ L Na ltac:(lia) R W) as (o&h&j&Time2&New&Fresh&_).
 pose proof (recent _ _ _ _ Span) as Eq. rewrite (recent _ _ _ _ New) in Eq. inversion Eq;subst o0.
 destruct Pair as [_ [U [V [Al _]]]].
 pose proof (prefix _ _ _ _ (S y) L ltac:(lia)) as Ly.
 assert (Ny:StqFastTypeQNoA.rv32im s (S y)) by (intros z m Z;apply N;lia).
 pose proof (PipelineLoadHeldMmGapTime.age _ _ _ _ o _ Ly Ny U R (proj1 (proj2 (proj2 New))) Al) as Age.
 assert (Y:(S y<w)%nat).
 { destruct (Nat.eq_dec w (S y)) as [Eqw|];[|lia]. subst w. exfalso. exact (PipelineLoadHeldMmGapTime.gap _ _ _ _ Ly Ny ltac:(lia) G Al). }
 exists k,o. split;[|exact (conj Old New)].
 destruct (le_lt_dec o k) as [Ok|Young];[exact Ok|exfalso].
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L Na (FrontRetired.pending _ _ _ _ L Na))) as D.
 refine (PipelineLoadHeldMmSeniority.absent init env s a n k i w h o j La Nx M
   ltac:(intros x J;apply D;lia) Time Br ltac:(lia) Fresh Mist _).
 destruct Old as [_ [On [Push Rest]]].
 refine (NpcDeepLdProtect.back init env s q k a i _ (DutEdge.previous _ _ _ _ La) Q
   (proj1 (proj1 (proj2 Br))) B (proj2 Time) Push Code _ (Hit a ltac:(lia))).
 intros p J. split;[exact (proj2 (Rest p J))|].
 destruct p as [|p];[lia|]. destruct (Nat.eq_dec p k) as [->|Ne];[exact On|].
 exact (proj1 (Rest p ltac:(lia))).
Qed.
End PipelineLoadHeldMmPrior.
