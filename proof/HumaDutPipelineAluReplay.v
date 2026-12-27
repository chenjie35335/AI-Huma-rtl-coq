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
From Huma Require Import HumaDutGprLastOp HumaDutGprIqFire HumaDutWbRobOrdinary
 HumaDutNpcDeepLdIqReturn HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutExAlu HumaDutLdEnable.
From Huma Require Import HumaDutPipelinePending.

From Huma Require Import HumaDutGprLastTrace.

From Huma Require Import HumaDutNpcDeepLdIqStall.

From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
From Huma Require Import HumaDutWbRobRetained HumaDutPipelineAluEffect HumaDutGprLast HumaDutGprLastAlu
 HumaDutArbReplay HumaDutArbResults HumaDutArbInteger HumaDutArbExec HumaDutWbRobExclusive HumaDutFrame.
Module PipelineAluReplay.
Import WbRobNonzero WbRobTransition.
Definition issued c (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 PipelineAluEffect.issued c s k p n t m.
Theorem from_issue init env s k i c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> issued c s k i -> ArbReplay.read s k i=PipelineAluEffect.result s k c.
Proof.
 intros L E R T x O NZ Tag Sup.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelinePending.combined _ _ _ _ K B) as [G Cover].
 pose proof (proj1 (NpcDeepLdIqReturn.maintained _ _ _ _ K B
   (PipelineJoint.sufficient _ _ _ _ K B G))) as Resp.
 pose proof (NpcDeepLdIqReturn.isolate _ _ _ _ K B Resp) as Iso.
 pose (n:=RobPhysical.index (fst(s k)) i).
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 assert (Delivery:forall t m,allocated_lane s k n t m -> GprLast.delivery s k n (Prf.preg (fst(s k)) i) t m).
 { intros t m A.
   pose proof (GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) as Ord.
   split;[exact (WbRobOrdinary.mask _ _ _ _ _ _ _ K A Ord)|].
   intros p P C. pose proof (Sup _ _ A p P C) as D. split.
   + intro X. exfalso. assert (A0:allocated_lane s p n t m).
     { destruct A as [[_ [Z Q]] Y]. split;[|exact Y]. split;[lia|].
       split;[exact Z|]. intros q H. apply Q;lia. }
     pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Run.
     exact (Iso p n t m (proj2 P) A0 (GprIqFire.fired _ _ _ _ _ _ _ K A Ord) N (proj1 (Run p ltac:(lia))) X).
   + intros w l r M X Z.
     destruct (PipelineAluEffect.produced _ _ _ _ _ _ _ _ _ L E R T O NZ A P D _ _ _ M X Z) as (Safe&Write&Dest&_).
     destruct (allocated_tag _ _ _ _ _ L E Tag) as (u&v&_&U&Y&_).
     destruct (U _ _ A) as [-> ->]. exact (conj Safe (conj Write (eq_trans Dest (eq_sym Y)))).
 }
 destruct (GprLast.final _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) T)) Tag Delivery)
   as (t&m&p&j&A&P&C&J&Rec&Eq).
 rewrite Eq. apply GprLastAlu.merge;[exact (proj1 (proj2 J))|]. intros z Member.
 destruct (WbRobExclusive.from_lane _ _ _ _ z Member) as (l&r&M&Hit&->).
 pose proof (proj1 J) as JK.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ j K ltac:(lia))) as [d H].
 rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H
    (GprLastAlu.linked _ _ _ _ ArbExec.routes_checked M)).
   pose proof (Sup _ _ A p ltac:(lia) C) as D.
   pose proof (PipelineLsu.resolve init env s k i t m j L E R Tag A
     (GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) ltac:(lia) Rec) as Lsu. fold n in Rec.
   destruct (GprLastPath.integer_route _ _ _ _ Lsu M Hit) as [w Map].
   destruct (PipelineLastHit.same init env s k i t m p j w l r L E R Tag A
      (GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) P C J Rec Map Hit) as [-> [En Y]].
   exact (proj2 (proj2 (proj2 (PipelineAluEffect.produced init env s k i c t m p L E R T O NZ A ltac:(lia)
     D _ _ _ Map En Y)))).
Qed.
End PipelineAluReplay.
