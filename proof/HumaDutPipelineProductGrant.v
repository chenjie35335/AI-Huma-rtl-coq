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
Module PipelineProductGrant.

Import WbRobRetained StqFastTypeQBHeldOneIssue CsrPathRowIssue GprIqLayout.
Theorem dispatched init env s k i t m p q l :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 let n:=RobPhysical.index (fst(s k)) i in
 WbRobNonzero.allocated_lane s k n t m ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineProductTrace.arithmetic x -> bitSlice x 7 12<>0 ->
 (q<p<=k)%nat -> (S(S t)<=p)%nat -> emission s p n q l ->
 (S(S t)<=q)%nat /\ GprIqGrant.route s t m q (arg l) /\
 PipelineProductPacket.fields (Bus.word (fst(s q)) (arg l)) x (WbRobOwned.rename s t m).
Proof.
 intros L E n A T x O NZ Q Birth (J&B&F&Y&Fr&U).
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
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K A0 A) as [-> ->]. split;[exact R|].
 pose proof (PipelineProductSource.allocated _ _ _ _ _ _ _ L E A T O NZ) as Ctrl.
 assert (Bound:0<=WbRobOwned.rename s t m<2^7).
 { unfold WbRobOwned.rename,WbRobOrigin.tag,StqWrite.cut. exact (bitSlice_bounds 161 (161+7) _). }
 pose proof (GprIqHistory.arrived _ _ _ _ _ _ _ D
    (fun v W=>proj2 (proj2 (Run v W))) (GprIqGrant.select _ _ _ _ _ _ _ D Route)) as Arr.
 exact (conj Route (PipelineProductPacket.transfer _ _ _ _ _ _ H (proj1 M) Bound Ctrl Arr)).
Qed.
End PipelineProductGrant.
