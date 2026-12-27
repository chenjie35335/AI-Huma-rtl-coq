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
 HumaDutCsrPathCompletion HumaDutCsrPathGroupDone HumaDutStqFastTypeQBHeldSelectAlu HumaDutNpcDeepLdIqMemory
 HumaDutNpcDeepPartSource HumaDutGprIqFire HumaDutRobFlags HumaDutPipelineJoint
 HumaDutWbRobLoadFire HumaDutWbRobGeneration HumaDutRobDoneHistory HumaDutNpcDeepTagUnited HumaDutCsrPathRequest HumaDutCsrPathProgress HumaDutCsrPathHead.

Module PipelineSeipOwner.
Import WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k i:nat).
Let old:=fst(s k).
Let n:=RobPhysical.index old i.
Hypothesis L:DutTrace.legal init env s (S k).
Hypothesis E:Priority.event (env k) (env (S k)) old i.
Hypothesis R:StqFastTypeQNoA.rv32im s k.
Hypothesis Ty:RobFlags.kind old i=7.
Let K:=DutEdge.previous _ _ _ _ L.
Let B:=StqFastTypeQNoA.plain _ _ _ _ K R.
Lemma index:(n<128)%nat.
Proof. destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I)). Qed.
Lemma owns t m p : allocated_lane s k n t m -> (S(S t)<=p<k)%nat -> CsrPathGroupDone.owns (fst(s p)) n.
Proof.
 intros A P. pose proof index as N.
 split.
 - intro C. pose proof (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E Ty) _ _ A) as Ord.
   assert (A0:allocated_lane s p n t m).
   { destruct A as [[_ [Z Q]] Y]. split;[|exact Y]. split;[lia|].
     split;[exact Z|]. intros q H. apply Q;lia. }
   apply (NpcDeepLdIqMemory.excluded init env s p n t m (prefix _ _ _ _ (S p) K ltac:(lia))
     A0 (GprIqFire.fired _ _ _ _ _ _ _ K A Ord) N
     (PipelineJoint.plain s k p B (Nat.lt_le_incl p k (proj2 P)))
     (proj1 (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A)) p ltac:(lia)))).
   destruct (NpcDeepPartSource.source _ _ _ _ _ (prefix _ _ _ _ p K ltac:(lia)) C)
    as [(r&q&J&V&_&F)|D];[left;exists r,q;auto|now right].
 - intros w l r M X Z.
   destruct (PipelineRecovery.ticket _ _ _ _ K B) as [Launch Guard].
   pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k K B
    (FrontRetired.pending _ _ _ _ K B) Launch Guard) as History.
   destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&Route).
   destruct (History p n u ltac:(lia) N U X Z) as (q&CT&[(Q&F&Tag&Run) _]&_&_&Em).
   pose proof (PipelineSeipEmission.dispatched init env s k i t m p q u L E A Ty ltac:(lia) ltac:(lia) Em) as Op.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q K ltac:(lia))) as [d H].
   destruct (PipelineSeipClass.serial _ _ _ _ _ _ H U Op CT) as [-> [_ [D V]]].
   exact (conj eq_refl (conj D V)).
Qed.
Theorem contract:CsrPathGroupDone.contract env s k n.
Proof.
 split.
 - exact (RobHistory.valid_redirect _ _ _ _ (proj1 (NpcDeepTagUnited.shared _ _ _ _ K B (FrontRetired.pending _ _ _ _ K B)))).
 - intros t m A p P _. refine (owns t m p _ P). exact (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ K A)).
Qed.
Theorem fired : LdEnable.trap old=false -> CsrPathProgress.fired env s k.
Proof.
 intro T. exact (CsrPathGroupDone.fires _ _ _ _ _ L E T
   (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E Ty)) contract).
Qed.
End Step.
End PipelineSeipOwner.
