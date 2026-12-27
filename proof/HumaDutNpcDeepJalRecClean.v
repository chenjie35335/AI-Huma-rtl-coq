From Coq Require Import Lia ZArith.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutFrame HumaDutRobDoneHistory
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBCpPaid HumaDutStqFastTypeQBCpFlush
 HumaDutStqFastTypeQBCpControl HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited
 HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRReady
 HumaDutStqFastTypeQBPaidResolve HumaDutStqFastTypeQBPaidDeferred
 HumaDutStqFastTypeQBRestoreOwner HumaDutStqFastTypeQBPipeOrder HumaDutStqFastTypeQBPipeControl
 HumaDutStqFastTypeQBTime HumaDutNpcDeepJalRecRank HumaDutNpcDeepJalRecAll
 HumaDutNpcDeepJalRecRelease HumaDutNpcDeepJalRecSource.
Module NpcDeepJalRecClean.
Theorem payment init env s x :
 DutTrace.legal init env s (S x) -> StqFastTypeQPlain.no_atomic s (S x) ->
 StqFastTypeQBUnited.pending env s (S x) ->
 DutTrace.signal (env x) reset_n_id 1 1 -> DutTrace.signal (env (S x)) reset_n_id 1 1 ->
 StqFastTypeQBCpPaid.payment (fst (s x)).
Proof.
 intros J N U P R.
 pose proof (DutEdge.previous _ _ _ _ J) as O.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N U) as (D&Q&W&B).
 pose proof (proj2 (proj2 (NpcDeepTagUnited.maintained _ _ _ _ J N U))) as G.
 assert (Nx:StqFastTypeQPlain.no_atomic s x) by (intros q i H;apply N;lia).
 assert (Dx:RobHistory.redirects env s x) by (intros q H;apply D;lia).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ O Dx Nx
   (proj1 (StqFastTypeQRProof.maintained _ _ _ _ O Dx Nx ltac:(intros q H;apply Q;lia)))) as Z.
 apply (StqFastTypeQBPaidResolve.order _ _ _ _ J
   (conj (proj1 Z) (conj (StqFastTypeQRReady.derived _ _ _ _ O Dx Nx Z) (conj Dx Nx))) Z P R).
 apply (StqFastTypeQBPaidDeferred.retire _ _ _ _ J Dx ltac:(intros q Y;apply W;lia)
   ltac:(intros q Y;apply B;lia) P R).
 intros i u m t I M C T r b k K Y E V. pose proof (proj1 (proj1 C)) as H.
 pose proof (StqFastTypeQBTime.rename_bound _ _ _ _ T) as H0.
 apply (StqFastTypeQBRestoreOwner.protect _ _ _ _ r b t u k J D G W ltac:(lia) K E V).
 destruct (StqFastTypeQBPipeOrder.deliver _ _ _ _ r b k t m u J D G W ltac:(lia) K E V Y T
   (proj1 (proj2 (proj2 C)))) as (a&Z0&R0&H1).
 exists a. split;[exact Z0|]. split;[exact R0|]. split;[exact H1|].
 exact (StqFastTypeQBPipeControl.kinds _ _ _ _ J a b r k ltac:(lia) K E R0 H1).
Qed.
Theorem clean init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepJalRecRank.valid env s j ->
 StqFastTypeQBCpFlush.clean env s j.
Proof.
 induction j as [|j IH];intros L N V;[intros x X;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 assert (N0:StqFastTypeQPlain.no_atomic s j) by (intros x y M;apply N;lia).
 pose proof (NpcDeepJalRecAll.prefix env s (S j) j ltac:(lia) V) as V0.
 pose proof (IH J N0 V0) as C.
 intros x X P R. destruct (Nat.eq_dec (S x) j) as [Eq|Z];[|exact (C x ltac:(lia) P R)].
 subst j. refine (payment _ _ _ _ J N0 _ P R).
 exact (StqFastTypeQBCpControl.reduce _ _ _ _ J N0 (NpcDeepJalRecRelease.reduce _ _ _ _ J N0 V0 C)).
Qed.
Theorem reduce init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepJalRecRank.valid env s j ->
 StqFastTypeQBCpControl.local env s j.
Proof.
 intros L N V. exact (NpcDeepJalRecRelease.reduce _ _ _ _ L N V (clean _ _ _ _ L N V)).
Qed.
Theorem history init env s j : DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> NpcDeepJalRecRank.valid env s j ->
 NpcDeepJalRecSource.protocol env s j.
Proof.
 intros L N V. exact (NpcDeepJalRecRelease.history _ _ _ _ L N V (clean _ _ _ _ L N V)).
Qed.
End NpcDeepJalRecClean.
