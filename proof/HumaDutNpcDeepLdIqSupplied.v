From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutPriority HumaDutEdge HumaDutGprOrigin HumaDutCsrIrq
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero
 HumaDutWbRobTransition HumaDutGprLast HumaDutPrf HumaDutLoadCore.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutArbResults HumaDutPipelineDelivery HumaDutGprLastPath HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOrigin HumaDutExAlu HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqAlu HumaDutNpcDeepLdIqTicket
 HumaDutStqFastTypeQBHeldCover HumaDutPipelinePending.

From Huma Require Import HumaDutNpcDeepLdIqLaunch HumaDutReadRoute HumaDutPipelineRecovery.
Module NpcDeepLdIqSupplied.
Import WbRob WbRobRetained WbRobNonzero WbRobTransition LoadLogic StqFastTypeQBHeldSelectAlu.
Definition supplied (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in let a:=Prf.preg (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 (forall u, (u<6)%nat -> enabled (fst(s p)) (win u)=true ->
    rob_idx (fst(s p)) (win u)=Z.of_nat n ->
    flag (fst(s p)) 236994=false /\ flag (fst(s (Nat.pred p))) (held u)=false /\
    NpcDeepLdIqLaunch.data (fst(s(Nat.pred p))) (fst(s(S k))) u) /\
 forall j, (p<=j)%nat -> GprLast.last s a k j ->
   GprLastPath.lsu (fst(s j)) a /\
   forall w l r, In (w,(l,r)) mapping -> ArbResults.hit (fst(s j)) a l r=true ->
      rob_idx (fst(s j)) w=Z.of_nat n.
Theorem reduce init env s k i c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> bitSlice x 7 12<>0 ->
 supplied s k i -> PipelinePending.supplied s k i.
Proof.
 intros L E R T x O NZ Sup.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelineRecovery.ticket _ _ _ _ K B) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k K B
  (FrontRetired.pending _ _ _ _ K B) Launch Guard) as History.
 pose (n:=RobPhysical.index (fst(s k)) i).
 intros t m A p P C. destruct (Sup _ _ A _ P C) as [D Y]. split;[|exact Y].
 intros w l r M X Z. destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&Route).
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 destruct (History p n u ltac:(lia) N U X Z) as (q&CT&[(Q&_&_&Run) _]&_&_&Em).
 destruct (NpcDeepLdIqAlu.fired init env s k i t m p q u c L E A T O NZ ltac:(lia) ltac:(lia) Em Run) as (Birth&Fire).
 destruct (D u U X Z) as (NoRepair&Stall&Values).
 pose proof (prefix _ _ _ _ p K ltac:(lia)) as Pp.
 destruct (NpcDeepLdIqLaunch.direct _ _ _ _ _ _ _ Pp Q CT Fire Stall) as [-> Sel].
 destruct (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A)) p ltac:(lia)) as (_&Clear&_).
 destruct (Frame.at_edge _ _ _ _ Pp) as [d H].
 assert (Quiet: flag (fst(s p)) 53563=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)))),Clear,NoRepair. reflexivity. }
 exact (NpcDeepLdIqLaunch.witnessed s k p n t m u l r U Route Birth Em Sel Values Quiet).
Qed.
End NpcDeepLdIqSupplied.
