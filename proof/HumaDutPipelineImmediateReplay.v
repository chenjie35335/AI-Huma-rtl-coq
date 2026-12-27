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
From Huma Require Import HumaDutPipelineImmediateStall HumaDutMoveRoute HumaDutUpperExecution
 HumaDutPipelineImmediateTrace.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero HumaDutArbIssue
 HumaDutArbExec HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval.
From Huma Require Import HumaDutPipelineResult.
Module PipelineImmediateReplay.
Definition data op (s:nat->IFF) k i use_pc x y :=
 let prev:=fst (s k) in let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
 a<>0 /\ (forall t m,WbRobNonzero.allocated_lane s k n t m -> GprLast.delivery s k n a t m) /\
 forall t m p j,WbRobNonzero.allocated_lane s k n t m -> (S(S t)<=p<=j)%nat -> WbRobTransition.clears s p n ->
 GprLast.last s a k j -> WbRobRetained.recorded_tag (fst(s j)) n=a ->
 forall l r,In (l,r) (List.combine ArbIssue.lanes ArbExec.routes) ->
 ArbResults.hit (fst(s j)) a l r=true ->
 PipelineImmediateOp.execution op (fst(s j)) use_pc x y (ReadZero.id (ArbExec.result r)).
Import WbRobNonzero WbRobTransition.
Definition issued (s:nat->IFF) k i x a :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 PipelineImmediateStall.issued s p n t m x a.
Theorem run init env s k i a op y :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineImmediateTrace.arithmetic x -> PipelineImmediateTrace.imm_bit x=PipelineImmediateEval.immediate op -> PipelineImmediateOp.matches op x -> PipelineImmediateEval.top op (bitSlice x 25 32) -> (x mod 128=19 -> MoveRoute.marker s k i<>1) -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> issued s k i x a ->
 (forall t m, allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
  forall p, (S(S t)<=p<k)%nat -> clears s p (RobPhysical.index (fst(s k)) i) ->
  PipelineImmediateStall.supplied s p (RobPhysical.index (fst(s k)) i) t m op x y) ->
 data op s k i (PipelineImmediateTrace.pc x) a y.
Proof.
 intros L E R T x O Mode Match Top No NZ Tag Sup Sup2.
 refine (PipelineResult.run init env s k i (fun st z=>PipelineImmediateOp.execution op st
    (PipelineImmediateTrace.pc x) a y z) L E R Tag
    (fun t m A=>PipelineImmediateStall.any _ _ _ _ _ _ _ L E A T O No) _).
 intros t m A p P C.
 exact (PipelineImmediateStall.produced _ _ _ _ _ _ _ _ _ op y L E R T O Mode Match Top No NZ A P
    (Sup t m A p P C) (Sup2 t m A p P C)).
Qed.
Theorem execute init env s k i a op :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineImmediateTrace.supported x -> PipelineImmediateEval.immediate op=true -> PipelineImmediateOp.matches op x -> PipelineImmediateEval.top op (bitSlice x 25 32) -> (x mod 128=19 -> MoveRoute.marker s k i<>1) -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> issued s k i x a -> data op s k i (PipelineImmediateTrace.pc x) a (PipelineImmediateTrace.imm x).
Proof.
 intros L E R T x O Mode Match Top No NZ Tag Sup.
 refine (run _ _ _ _ _ _ op _ L E R T (or_introl O) _ Match Top No NZ Tag Sup _).
 - rewrite Mode. unfold PipelineImmediateTrace.imm_bit. fold x. destruct O as [O|[O|O]];rewrite O;reflexivity.
 - intros t m A p P Cl u U En Y q Q G. now rewrite Mode.
Qed.
Theorem from_issue init env s k i a :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 PipelineImmediateTrace.encoding x -> (x mod 128=19 -> MoveRoute.marker s k i<>1) -> bitSlice x 7 12<>0 ->
 Prf.preg (fst(s k)) i<>0 -> issued s k i x a -> UpperExecution.data s k i (PipelineImmediateTrace.pc x) a (PipelineImmediateTrace.imm x).
Proof.
 intros L E R T x O No NZ Tag Sup.
 refine (execute _ _ _ _ _ _ PipelineImmediateEval.Plus L E R T (proj1 O) eq_refl _ I No NZ Tag Sup).
 change (PipelineImmediateTrace.fn x=0). unfold PipelineImmediateTrace.fn.
 assert (Z:(x mod 128=?51)=false) by (apply Z.eqb_neq;destruct (proj1 O) as [A|[A|A]];lia).
 rewrite Z. destruct (x mod 128=?19) eqn:Y;[apply (proj2 O);now apply Z.eqb_eq|reflexivity].
Qed.
End PipelineImmediateReplay.
