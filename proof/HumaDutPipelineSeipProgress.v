From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutReadZero HumaDutPipelineDelivery
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutWbRobOwned HumaDutGprOrigin HumaDutStqWrite HumaDutBus
 HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutPipelineRecovery.

From Huma Require Import HumaDutPipelineSeipClass HumaDutPipelineSeipEmission HumaDutCsrPathClassHistory
 HumaDutCsrPathGroupDone HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLdIqMemory
 HumaDutNpcDeepPartSource HumaDutGprIqFire HumaDutRobFlags HumaDutPipelineJoint
 HumaDutWbRobLoadFire HumaDutWbRobGeneration HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutCsrPathRequest HumaDutCsrPathProgress HumaDutCsrPathHead.
From Huma Require Import HumaDutSlots HumaDutPipelineSeipOwner HumaDutPipelineSeipAddress HumaDutCsrPathLink
 HumaDutCsrPathWindow HumaDutCsrPathSerialLive HumaDutCsrPathBundle HumaDutCsrPathRoute HumaDutSequential
 HumaDutCsrNormalBuffer HumaDutCsrNormalHistory HumaDutCsrPathAllocation HumaDutCsrPathCommit
 HumaDutGprIqDispatch HumaDutCsrPathIqPairControl HumaDutCsrPathGpr.

Module PipelineSeipProgress.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Let i:=Slots.slot (env(S k)).
Let old:=fst(s k).
Let x:=Sequential.fetch env s k i.
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis R:StqFastTypeQNoA.rv32im s k.
Hypothesis Ty:RobFlags.kind old i=7.
Hypothesis T:LdEnable.trap old=false.
Lemma source : CsrPathRequest.instruction s k old i=x.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P R) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as A.
 exact (proj1 (FrontRetired.exact_word _ _ _ _ i P A)).
Qed.
Lemma candidate : CsrPathRequest.candidate x=true.
Proof. rewrite <-source. exact (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E Ty)). Qed.
Lemma fresh : CsrPathRequest.write x=true ->
 CsrPathRoute.grant old i=true /\ ~PipelineSeipAddress.stale s k.
Proof.
 intro W. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSeipOwner.fired _ _ _ _ _ L E R Ty T) as F.
 destruct (CsrPathProgress.witnessed _ _ _ _ P F) as (h&V&U).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V U) as (K&u&p&G&row&[Z [_ Take]]&Put).
 assert (D:CsrPathLink.fields (CsrPathLink.src s h) x).
 { rewrite <-source. refine (proj2 (CsrPathAllocation.single _ _ _ _ _ _ L E T K (conj V (or_intror U))
    (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) _)).
   intros t m A. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A G) as [<- <-].
   apply (GprIqDispatch.select _ _ _ _ _ _ _ P A
     (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)).
   exists row,0%nat. split;[exact Z|]. split;[lia|]. split;[reflexivity|exact (conj Put Take)]. }
 pose proof (eq_trans (CsrPathLink.issue _ _ _ _ _ _ P V D) W) as Y.
 pose proof (CsrPathWindow.persist _ _ _ _ _ P V Y) as Valid.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (CsrPathHead.grant _ _ _ _ i L I E) as Gr. fold old in Gr,Valid. split.
 - rewrite Gr,Ty,T,Valid. reflexivity.
 - intros (q&Q&_&_&J&_). pose proof (CsrPathProgress.precedence s h k (proj1 V) Y) as Age.
   rewrite (U q ltac:(lia)) in J. discriminate.
Qed.
Theorem progress : CsrPathRequest.write x=true -> CsrPathBundle.progress env s k old i x.
Proof.
 intro W. unfold CsrPathBundle.progress. rewrite candidate,W. left.
 exact (PipelineSeipOwner.contract _ _ _ _ _ L E R Ty).
Qed.
End Step.
End PipelineSeipProgress.
