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
From Huma Require Import HumaDutGprOrigin HumaDutLdEnable.
From Huma Require Import HumaDutPipelinePending.

From Huma Require Import HumaDutPipelineLastHit HumaDutPipelineLsu.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero HumaDutArbIssue
 HumaDutArbExec HumaDutArbInteger HumaDutWbRobExclusive HumaDutGprLastAlu HumaDutBus HumaDutArbReplay HumaDutCsrIrq
 HumaDutPipelineProductStall HumaDutPipelineProductRead HumaDutExMulLookup HumaDutExAluGpr.
From Huma Require HumaMul.
From Huma Require Import HumaDutPipelineResult.
Module PipelineProductReplay.
Definition data (s:nat->IFF) k i z :=
 let prev:=fst (s k) in let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
 a<>0 /\ (forall t m,WbRobNonzero.allocated_lane s k n t m -> GprLast.delivery s k n a t m) /\
 forall t m p j,WbRobNonzero.allocated_lane s k n t m -> (S(S t)<=p<=j)%nat -> WbRobTransition.clears s p n ->
 GprLast.last s a k j -> WbRobRetained.recorded_tag (fst(s j)) n=a ->
 forall l r,In (l,r) (List.combine ArbIssue.lanes ArbExec.routes) ->
 ArbResults.hit (fst(s j)) a l r=true ->
 Bus.word (fst(s j)) (ReadZero.id (ArbExec.result r))=z.
Import WbRobNonzero WbRobTransition.
Theorem run init env s k i c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExMulLookup.encoding x c -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> PipelineProductRead.received PipelineProductStall.prior s k i ->
 data s k i (HumaMul.expected c (Bus.word (fst(s(S k))) 215200) (Bus.word (fst(s(S k))) 215215)).
Proof.
 intros L E R T x O NZ Tag Sup.
 refine (PipelineResult.run init env s k i (fun st z=>Bus.word st z=
    HumaMul.expected c (Bus.word (fst(s(S k))) 215200) (Bus.word (fst(s(S k))) 215215)) L E R Tag
    (fun t m A=>GprLastOp.ordinary _ _ _ _ _ _ _ L E A (proj1 O)) _).
 intros t m A p P C.
 exact (PipelineProductStall.produced _ _ _ _ _ _ _ _ c L E R T O NZ A P (Sup t m A p P C)).
Qed.
Lemma result_at start env s k i z :
  DutTrace.legal start env s (S k) ->
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  Priority.event (env k) (env (S k)) prev i ->
  CsrIrq.taken prev=false -> data s k i z ->
  ArbReplay.read s k i = z.
Proof.
  intros L prev st E R [NZ [D G]].
  destruct (GprLast.final _ _ _ _ _ L E R NZ D) as (t & m & p & j & A & P & C & J & T & X).
  rewrite X. destruct (ExAluGpr.inputs _ _ _ _ (WbRobRetained.prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L)
    ltac:(pose proof (proj1 J);lia))) as (d & H & I).
  apply GprLastAlu.merge;[exact (proj1 (proj2 J))|]. intros y Y.
  destruct (WbRobExclusive.from_lane _ _ ArbIssue.lanes ArbExec.routes y Y) as (l & r & M & V & ->).
  rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H (GprLastAlu.linked _ _ _ _ ArbExec.routes_checked M)).
  exact (G _ _ _ _ A P C J T l r M V).
Qed.
End PipelineProductReplay.
