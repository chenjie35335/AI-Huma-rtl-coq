From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutLdEnable HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqHistory HumaDutWbRobEnqueue HumaDutWbRobOwned
 HumaDutWbRobOrigin HumaDutGprOrigin HumaDutStqWrite HumaDutBus HumaDutLdEnable.
From Huma Require Import HumaDutPipelineProductTrace HumaDutPipelineProductSource
 HumaDutPipelineProductPacket.
From Huma Require Import HumaDutWbRobOrdinary HumaDutPipelineSeipType HumaDutPipelineSeipPacket HumaDutCsrPathClassHistory HumaDutRobFlags HumaDutGprLastOp HumaDutStqFastTypeLink.
Module PipelineSeipEmission.

Import WbRobRetained StqFastTypeQBHeldOneIssue CsrPathRowIssue GprIqLayout.
Theorem dispatched init env s k i t m p q l :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 let n:=RobPhysical.index (fst(s k)) i in
 WbRobNonzero.allocated_lane s k n t m ->
 RobFlags.kind (fst(s k)) i=7 ->
 (q<p<=k)%nat -> (S(S t)<=p)%nat -> emission s p n q l ->
 StqWrite.cut (Bus.word (fst(s q)) (arg l)) 0 5=6.
Proof.
 intros L E n A Ty Q Birth (J&B&F&Y&Fr&U).
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as D.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ D (proj1 J) B F)
   as (a&b&[r [Z V]]&Route&M&Tag&Run).
 pose proof (proj1 (proj1 Z)) as R.
 assert (N:(n<128)%nat).
 { destruct (RobPhysical.event _ _ _ _ _ L E) as (I&H&_).
   exact (proj1 (RobPort.coordinates _ _ H I)). }
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S a) K ltac:(lia))) as [d H].
 assert (Y0:WbRobEnqueue.targets (fst(s(S a))) n b) by exact (conj M (eq_trans (eq_sym Tag) Y)).
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H N Y0)) as Insert.
 assert (A0:WbRobNonzero.allocated_lane s k n a b).
 { split;[split;[lia|split;[exact Insert|]]|exact Y0].
   specialize (Fr a r Z). rewrite Y,Nat2Z.id in Fr.
   intros v W. destruct (Nat.lt_ge_cases v q);[apply Fr;lia|].
   destruct (Nat.lt_ge_cases v p);[apply U;lia|]. apply (proj2 (proj2 (proj1 A))).
   lia. }
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K A0 A) as [-> ->]. 
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E Ty)) as X.
 destruct (PipelineSeipPacket.clear _ _ _ _ _ L E Ty X) as (NZ&Kind&_).
 pose proof (GprLastOp.allocated _ _ _ _ n t m K N A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 rewrite Alloc in Kind.
 exact (PipelineSeipType.sent init env s t m q (arg l) D ltac:(lia) (proj1 M)
   (fun v W=>proj2 (proj2 (Run v W))) Route Kind).
Qed.
End PipelineSeipEmission.
