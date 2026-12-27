From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutGprOrigin HumaDutStqFastTypeQNoA
 HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobNonzero.
From Huma Require Import HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutArithmetic HumaDutStqFastTypeQNoA HumaDutSlots.
From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutAddMove.
From Huma Require Import HumaDutPipelineOperandGrant HumaDutNpcDeepLdIqFetch HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutPipelineSourceValue.
Module PipelineOperandWindow.
Import WbRobNonzero PipelineOperandGrant.
Definition ready (s:nat->IFF) k i q x :=
 let v:=AddMove.version (fst(s k)) k i x in
 0<snd v<128 -> StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
 StqFastTypeQBHeldSeedOnce.pending s q (snd v).
Lemma reduce init env s k i t m q x :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQPlain.no_atomic s (S k) ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (S t<q<Nat.pred k)%nat -> ready s k i q x -> available s k i q x.
Proof.
 intros L E N A J D. refine (PipelineSourceValue.read init env s k i t m q x false L E A J _).
 intros V. exact (conj N (D V)).
Qed.
Theorem issued init env s k t m q u:
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (q<Nat.pred k)%nat -> (u<6)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (x mod 128=19 \/ x mod 128=23 \/ x mod 128=55) ->
 (x mod 128=19 -> StqFastTypeQPlain.no_atomic s (S k) /\ ready s k i q x) ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=(if x mod 128=?19 then word (fst(s(S k))) 215200 else 0) /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=0.
Proof.
 intros L i E R C x A J U G O X.
 refine (PipelineOperandGrant.issued _ _ _ _ t m q u L E R C A ltac:(lia) U G O _).
 intro K. destruct (X K) as [N D]. apply (reduce _ _ _ _ _ t m q x L E N A);[|exact D].
 destruct G as (g&l&h&[T _]&_);lia.
Qed.
End PipelineOperandWindow.
