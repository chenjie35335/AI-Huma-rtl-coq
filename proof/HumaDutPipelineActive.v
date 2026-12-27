From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchReplay HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutMatchPath
  HumaDutMatchHistory HumaDutMatchWrite HumaDutMatchRoutes HumaDutMatchMux HumaDutMatchRead
  HumaDutMatchSource HumaDutChecker HumaDutPriority HumaDutLoadDecode HumaDutMatchFtqRead.
Import MatchReplay MatchPipeEdge MatchDecodeBus.
From Huma Require Import HumaDutPipelineTimes HumaDutMatchRobPath HumaDutWbRobRetained.
From Huma Require Import HumaDutWbRobIngress HumaDutRobDoneAllocation HumaDutRobDoneBank HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutGprOriginMatch HumaDutWbRobEdge HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobGeneration HumaDutWbRobEnqueue HumaDutWbRobOrigin.
From Huma Require Import HumaDutPipelineOrigin HumaDutNpcDeepJalIbAgeGeneration
 HumaDutNpcDeepLifeAllocate HumaDutStqFastTypeQBOrigin HumaDutGprOriginCommit
 HumaDutGprOriginLink HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSharedIssue.
Module PipelineActive.
Import MatchRobPath.
Definition enabled s q := match q with O=>false | S _=>flag (at_cycle s q) PhysicalGuard.running end.
Definition sample env s k q := request env s (Nat.pred q) k.
Lemma slot env s k r j x :
 rob env s j k r=Some x <->
 exists b, PipelineOrigin.window (enabled s)
   (fun q=>flag (at_cycle s q) (id (MatchWrite.enable r))) j b /\ sample env s k b=Some x.
Proof.
 apply (PipelineOrigin.exact_source _ _ _ (fun q=>rob env s q k r) eq_refl).
 intros [|q];reflexivity.
Qed.
Lemma replay init env s j i t m a :
 DutTrace.legal init env s j ->
 let k:=Z.to_nat (MatchRead.robid (at_cycle s j) i) in
 WbRobGeneration.origin env s j k t m -> rename_time env s (S t)=Some a ->
 retired env s j i=Some (a,m).
Proof.
 intros L k G A. destruct (WbRobGeneration.held _ _ _ _ _ _ G) as (T&N&_).
 unfold retired. fold k. destruct (nth_error MatchHistory.rows k) as [r|] eqn:R.
 2: { apply nth_error_None in R. rewrite MatchReplay.sized in R. lia. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N (proj2 G)) as [W C].
 assert (Run:forall q,(S t<=q<j)%nat -> enabled s q=true).
 { intros [|q] Q;[lia|]. exact (NpcDeepLifeAllocate.enabled _ _ _ _
    (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia))
    (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ (proj1 G) _ Q)). }
 apply slot. exists (S t). split.
 - split;[lia|]. split;[apply Run;lia|]. split.
   + rewrite (GprOriginMatch.same _ _ _ R) in W. exact W.
   + intros q Q. split;[apply Run;lia|].
     pose proof (proj2 (proj2 (proj1 G)) q ltac:(lia)) as U.
     rewrite (GprOriginMatch.same _ _ _ R) in U. exact U.
 - change (request env s t k=Some (a,m)). unfold request.
   change (MatchMux.chosen (at_cycle s (S t)) (MatchPath.route k)=Some (WbRobEnqueue.lane m)) in C.
   rewrite C,A. assert (B: (m<8)%nat) by exact (proj1 (proj1 (proj2 G))).
   clear - B. do 8 (destruct m;[reflexivity|]);lia.
Qed.
End PipelineActive.
