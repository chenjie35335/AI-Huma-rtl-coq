From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutCsrPathIqOperandMap HumaDutPipelineRegisterReference HumaDutAddMove
 HumaDutStqDataVersion.
From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqFetch HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBHeldSeedOnce HumaDutStqFastTypeQBHeldWideTime.
Module PipelineSourceValue.
Import WbRobNonzero PipelineRegisterReference.
Definition ready (s:nat->IFF) k i q x b :=
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 StqFastTypeQPlain.no_atomic s (S k) /\
 StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
 StqFastTypeQBHeldSeedOnce.pending s q (snd v).
Theorem read init env s k i t m q x b :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (S t<q<Nat.pred k)%nat -> ready s k i q x b ->
 let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Proof.
 intros L E A [T J] D v V. destruct (D V) as [N [W X]].
 pose (a:=CsrPathIqOperandMap.src x b).
 assert (B:0<=a<32).
 { unfold a,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (H:v=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a))
   by (destruct b;reflexivity).
 destruct (a=?0) eqn:Z;[rewrite H in V;cbn in V;lia|].
 apply Z.eqb_neq in Z. rewrite H in V |- *. fold v in W,X. rewrite H in W,X.
 pose proof (AddMove.bounded (fst(s k)) k i a) as Time.
 exact (NpcDeepLdIqFetch.read init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
   N A ltac:(lia) T ltac:(lia) V W X).
Qed.
End PipelineSourceValue.
