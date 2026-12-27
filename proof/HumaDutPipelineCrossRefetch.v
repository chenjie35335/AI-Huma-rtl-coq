From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
From Huma Require Import HumaDutPipelineAdjacentLane HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentOrigin
 HumaDutPipelineAdjacentRob HumaDutPipelineRetired HumaDutStqFastTypeQBSpan HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBDispatchOrder HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQNoA
 HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeTail HumaDutContNextGate.
From Huma Require Import HumaDutPipelineAdjacentRepair HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutPipelineAdjacentCursor HumaDutPipelineAdjacentNeighbor HumaDutPipelineAdjacentSeam HumaDutPipelineAdjacentPosition
 HumaDutPipelineAdjacentPredecessor HumaDutPipelineAdjacentBoundary HumaDutStqFastTypeQBBirth
 HumaDutRobDonePhysical HumaDutWbRobGeneration HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineAdjacentSpan HumaDutPipelineAdjacentFlow HumaDutPipelineAdjacentHit
 HumaDutPipelineAdjacentMiss HumaDutPipelineAdjacentCorrection HumaDutPipelineAdjacentCleared
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpc
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeGate HumaDutNpcDeepJalIbAgeCapacity
 HumaDutNpcDeepJalIbAgeLaunch HumaDutNpcDeepJalIbEdge HumaDutEdge.
From Huma Require Import HumaDutPipelineLastConsume HumaDutPipelineAdjacentRefetch HumaDutPipelineAdjacentSequence HumaDutNpcDeepJalRead
 HumaDutPipelineAdjacentRestart HumaDutPipelineAdjacentHistory HumaDutCsrPathIqOrdered
 HumaDutRetire HumaDutSharedIssue HumaDutRobDoneHistory HumaDutRobDoneSpan HumaDutRobDoneOccupancy.
Module PipelineCrossRefetch.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgePush MatchFtqRead WbRobRetained ContGate.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=cycle s j.
Variables (r b v q:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis R:rst st=true.
Hypothesis A:active st O=true.
Hypothesis Path:FrontPacket.path env s j (ftq st O) r b v q.
Lemma at_origin: running env s r=true /\ 0<push (cycle s r) /\
 forall a m, MatchRobPath.retired env s j O=Some(a,m) -> (r<=a)%nat.
Proof.
 destruct (ContGate.context _ _ _ _ L) as (d&H&_&X).
 change (fst(s j)) with st in X. rewrite R in X.
 assert (J0:(0<j)%nat).
 { destruct j;[|lia].
   destruct L as (k & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ X Z). }
 unfold ContGate.active in A. apply Z.eqb_eq in A.
 pose proof (proj1 (proj2 (RobSpan.spec _ _ H) O) A) as B.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))) as S0.
 destruct (CsrPathIqOrdered.entry _ _ _ _ O L (conj J0 B)) as [Q0 Age].
 destruct (WbRobGeneration.source _ _ _ _ _ L (RobHistory.resident_source _ _ _ _ _ L J0 S0 Q0)) as (u&n&Q).
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N O _ _ ltac:(lia) Q) as [W (a&Y&E)].
 pose proof (proj1 (proj1 Q)) as T.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ Y) as Rename.
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as L0.
 pose proof (proj2 (proj2 (proj2 (PipelineAdjacentLane.source _ _ _ _ _ _ L0 (proj1 (proj2 Q)) Y)))) as Valid.
 destruct (PipelineAdjacentSeam.chosen_at _ _ _ _ _ _ _ L W E Valid) as (h&Source&J&Tot&Row).
 pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ Source (proj1 (proj2 (proj2 (proj2 Path))))) as Hr. subst h.
 destruct (PipelineAdjacentPredecessor.earlier _ _ _ _ _ _ _ _ L Source) as (_&Cur&Push&_).
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Source))))) as Range.
 split.
 - destruct (Nat.eq_dec r a) as [->|D].
   + destruct (StqFastTypeQBSpan.dispatch_safe _ _ _ _ _ _ L0 ltac:(lia) (proj1 (proj2 Q)) Y a ltac:(lia)) as [Power Clean].
     destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ a L ltac:(lia))) as [e Ob].
     unfold running,cycle. rewrite Power,(NpcDeepJalIbAgeLaunch.normal _ _ Ob Clean). reflexivity.
   + destruct (PipelineAdjacentSpan.birth _ _ _ _ L _ _ _ W E) as (g&[Bound Idle]&Last).
     pose proof (PipelineAdjacentSequence.origin _ _ _ _ _ _ _ Source Last) as Hg. subst g. apply Idle;lia.
 - split;[lia|]. intros a' m E'. rewrite E in E'. injection E' as <- <-. lia.
Qed.
Lemma bound a m:MatchRobPath.retired env s j O=Some(a,m) -> (r<=a)%nat.
Proof. exact (proj2 (proj2 at_origin) a m). Qed.
End Trace.
Theorem after init env s j x r b v q:
 DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 let st:=cycle s j in rst st=true -> active st O=true ->
 MatchDecodeBus.powered (env x)=true -> clear (cycle s x)=true ->
 FrontPacket.path env s j (ftq st O) r b v q -> (x<r)%nat ->
 (forall k,(x<k<r)%nat -> running env s k=true) ->
 (forall k,(x<k<r)%nat -> push (cycle s k)=0) ->
 NpcDeepJalRead.pc_at st (ftq st O) 0=word (cycle s x) 158389.
Proof.
 intros L N st R A Power Clear Path X Run No.
 destruct (at_origin _ _ _ _ _ _ _ _ L N R A Path) as (EndRun&Push&_).
 assert (All:forall k,(x<k<=r)%nat -> running env s k=true).
 { intros k B. destruct (Nat.eq_dec k r) as [->|D];[exact EndRun|apply Run;lia]. }
 destruct (PipelineLastConsume.first _ _ _ _ _ _ _ _ _ _ L Power Clear Path X Push All No)
   as (B&C&K&_&Y&Idle&D).
 pose proof (PipelineAdjacentRefetch.after _ _ _ _ L O ltac:(lia) x _ _ _ _ Path K C
   ltac:(intros z Z;apply Y;lia) Idle D) as Result.
 rewrite B in Result. exact Result.
Qed.
End PipelineCrossRefetch.
