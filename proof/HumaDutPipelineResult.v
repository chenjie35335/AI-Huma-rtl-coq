From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutGprOrigin HumaDutLdEnable
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobNonzero HumaDutWbRobTransition HumaDutPrf.
From Huma Require Import HumaDutPipelineDelivery HumaDutPipelineJoint HumaDutGprLastPath
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprIqFire HumaDutWbRobOrdinary HumaDutNpcDeepLdIqReturn
 HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutLdEnable.
From Huma Require Import HumaDutPipelinePending.

From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero
 HumaDutArbIssue HumaDutArbExec HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobOwned.
Module PipelineResult.
Import WbRobNonzero WbRobTransition WbRob.
Definition data (s:nat->IFF) k i (result:State->Z->Prop) :=
 let prev:=fst (s k) in let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
 a<>0 /\ (forall t m,WbRobNonzero.allocated_lane s k n t m -> GprLast.delivery s k n a t m) /\
 forall t m p j,WbRobNonzero.allocated_lane s k n t m -> (S(S t)<=p<=j)%nat -> WbRobTransition.clears s p n ->
 GprLast.last s a k j -> WbRobRetained.recorded_tag (fst(s j)) n=a ->
 forall l r,In (l,r) (List.combine ArbIssue.lanes ArbExec.routes) ->
 ArbResults.hit (fst(s j)) a l r=true ->
 result (fst(s j)) (ReadZero.id (ArbExec.result r)).
Theorem run init env s k i (result:State->Z->Prop) :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 Prf.preg (fst(s k)) i<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 (forall t m,allocated_lane s k n t m -> WbRobOrdinary.ordinary s t m) ->
 (forall t m,allocated_lane s k n t m ->
  forall p,(S(S t)<=p<k)%nat -> clears s p n ->
  forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
  WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
  regtag (fst(s p)) w=WbRobOwned.rename s t m /\ result (fst(s p)) (ReadZero.id (ArbExec.result r))) ->
 data s k i result.
Proof.
 intros L E R Tag n Ordinary Produce.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelinePending.combined _ _ _ _ K B) as [G Cover].
 pose proof (proj1 (NpcDeepLdIqReturn.maintained _ _ _ _ K B
   (PipelineJoint.sufficient _ _ _ _ K B G))) as Resp.
 pose proof (NpcDeepLdIqReturn.isolate _ _ _ _ K B Resp) as Iso.
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 split;[exact Tag|]. split.
 - intros t m A.
   pose proof (Ordinary t m A) as Ord.
   split;[exact (WbRobOrdinary.mask _ _ _ _ _ _ _ K A Ord)|].
   intros p P C. split.
   + intro X. exfalso. assert (A0:allocated_lane s p n t m).
     { destruct A as [[_ [Z Q]] Y]. split;[|exact Y]. split;[lia|].
       split;[exact Z|]. intros q H. apply Q;lia. }
     pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Run.
     exact (Iso p n t m (proj2 P) A0 (GprIqFire.fired _ _ _ _ _ _ _ K A Ord) N (proj1 (Run p ltac:(lia))) X).
   + intros w l r M X Z.
     destruct (Produce t m A p P C _ _ _ M X Z) as (Safe&Write&Dest&_).
     destruct (allocated_tag _ _ _ _ _ L E Tag) as (u&v&_&U&Y&_).
     destruct (U _ _ A) as [-> ->]. exact (conj Safe (conj Write (eq_trans Dest (eq_sym Y)))).
 - intros t m p j A P C J Rec. pose proof (proj1 J) as JK.
   pose proof (PipelineLsu.resolve init env s k i t m j L E R Tag A
     (Ordinary t m A) ltac:(lia) Rec) as Lsu. fold n in Rec.
   intros l r M Hit. destruct (GprLastPath.integer_route _ _ _ _ Lsu M Hit) as [w Map].
   destruct (PipelineLastHit.same init env s k i t m p j w l r L E R Tag A
      (Ordinary t m A) P C J Rec Map Hit) as [-> [En Y]].
   exact (proj2 (proj2 (proj2 (Produce t m A p ltac:(lia) C _ _ _ Map En Y)))).
Qed.
End PipelineResult.
