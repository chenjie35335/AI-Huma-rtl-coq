From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPrf.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.
From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutWbRobOrdinary.

From Huma Require Import HumaDutGprOriginCommit.

From Huma Require Import HumaDutWbRobExecution HumaDutWbRobTransition HumaDutWbRobLoadFire
 HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRobPacket HumaDutWbRob.
From Huma Require Import HumaDutGprLast.
From Huma Require Import HumaDutArithmetic HumaDutSequential.

From Huma Require Import HumaDutGprLastOp.
Module ArithmeticMask.
Import Sequential WbRob WbRobRetained WbRobNonzero WbRobExecution WbRobTransition GprLast.
Definition gates (s:nat->IFF) k n a t :=

  forall j, (S (S t)<=j<k)%nat -> clears s j n ->
    let st:=fst (s j) in
    (WbRobLoadFire.claims st n -> WbRobFall.int_hit st n) /\
    forall w l r, In (w,(l,r)) mapping -> enabled st w=true -> rob_idx st w=Z.of_nat n ->
      WbRobPacket.allowed st w=true /\ WbRobPacket.writes st w=true /\ regtag st w=a.

Definition data (s:nat->IFF) k i (accept:State->Z->Prop) :=
  let prev:=fst (s k) in let st:=fst (s (S k)) in
  let a:=Prf.preg prev i in let n:=RobPhysical.index prev i in
  a<>0 /\ (forall t m, allocated_lane s k n t m -> gates s k n a t) /\
  forall t m p j, allocated_lane s k n t m -> (S (S t)<=p<=j)%nat -> clears s p n ->
    last s a k j -> recorded_tag (fst (s j)) n=a ->
    accept (fst (s j)) a.

Lemma derive start env s k :
 DutTrace.legal start env s (S k) ->
 let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 Arithmetic.normal env s k i ->
 fetch env s k i mod 128=51 ->
 let n:=RobPhysical.index (fst (s k)) i in
 forall t m, allocated_lane s k n t m -> expects s t m.
Proof.
 intros L i E C O n t m A.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & _ & _ & R).
 destruct C as (_ & _ & _ & _ & _ & _ & _ & K).
 apply (WbRobOrdinary.mask _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) A).
 apply (GprLastOp.ordinary _ _ _ _ _ _ _ L E A).
 fold i in R |- *. rewrite <- (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E K),R.
 exact O.
Qed.
End ArithmeticMask.
