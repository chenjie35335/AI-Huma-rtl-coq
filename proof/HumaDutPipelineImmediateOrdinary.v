From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDonePort.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutStqWrite HumaDutWbRobOrdinary.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch.

From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutGprOpFlow HumaDutGprLastOp.
From Huma Require Import HumaDutPipelineImmediateTrace.
From Huma Require Import HumaDutMoveRoute HumaDutMoveUpperFacts HumaDutWbRobOrdinary.
Module PipelineImmediateOrdinary.
Import PipelineImmediateTrace.
Lemma ordinary start env s k i t m :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 WbRobNonzero.allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
 let z:=GprOrigin.source s k i in let x:=GprOriginMatch.insn z in
 LdEnable.trap (fst (s k))=false -> supported x ->
 (x mod 128=19 -> MoveRoute.marker s k i<>1) -> WbRobOrdinary.ordinary s t m.
Proof.
 intros L E A z x T K B.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:z<>0) by (intro X;pose proof K as O;unfold supported,x in O;rewrite X in O;destruct O as [O|[O|O]];discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 destruct A as [[B0 _] [[M _] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ t P ltac:(lia)) as Pt.
 assert (D:StqWrite.cut z 109 5=3).
 { unfold x in K. rewrite X in K,Y |- *. exact (PipelineImmediateTrace.sent _ _ _ _ _ GprOpFlow.Kind Pt M (or_introl K) Y). }
 unfold WbRobOrdinary.ordinary. rewrite <- X,D. split;[repeat split;reflexivity|].
 destruct K as [O|O].
 - specialize (B O). change (StqWrite.cut z 132 1<>1) in B.
   pose proof (bitSlice_bounds 132 133 z) as R. change (0<=StqWrite.cut z 132 1<2) in R. lia.
 - unfold x in O. rewrite X in O,Y |- *. exact (proj2 (MoveUpperFacts.sent _ _ _ _ _ Pt M O Y)).
Qed.
End PipelineImmediateOrdinary.
