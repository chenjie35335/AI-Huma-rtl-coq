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

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutStqFastTypeQBHeldTime.

Import StqFastTypeQBHeldTime.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast.

From Huma Require Import HumaDutNpcDeepLdIqBusyHistory HumaDutNpcDeepLdIqWakeAccount
 HumaDutCsrPathIqPairSource HumaDutRobDoneOrigin HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqAgPressure.
From Huma Require Import HumaDutPipelineHeldAg HumaDutNpcDeepLdIqAgAnswer HumaDutStqFastGate
 HumaDutStqDataMerge HumaDutStqFastTypeQBHeldOnceEdge.
Module PipelineHeldPort.
Import StqFastTypeQBWakeStart StqFastTypeQBWakeBroadcast NpcDeepLdIqBusyHistory WbRobRetained
 NpcDeepLdIqAgPressure NpcDeepLdIqAgAnswer.
Lemma excludes init env s t a k v h i :
 DutTrace.legal init env s t -> covers env s t -> (0<a<=h /\ h<k<t)%nat -> 0<v<128 ->
 ready env s a t -> StqFastTypeQBHeldOnceEdge.quiet s (S a) t v ->
 locked s k v t ->
 (forall n,owner s (S h) v n -> NpcDeepLdIqWakeAccount.issued s a h v n) ->
 request s h v k -> (12<=i<16)%nat ->
 StqDataMerge.hit (fst(s k)) v (StqFastGate.feed i)=false.
Proof.
 intros L C T V R Q K A D I. apply not_true_iff_false. intro H.
 destruct (PipelineHeldAg.tagged _ _ _ _ k _ _ L C ltac:(lia) V I H) as (n&Owner).
 pose proof (PipelineHeldAg.back _ _ _ _ k v n (S a) L C ltac:(lia) Q Owner) as O.
 assert (Y:exists p,(0<p<=h)%nat /\ StqFastTypeQBWakeBroadcast.event (fst(s p)) v /\
  (forall r,(p<r<=k)%nat -> owner s r v n) /\ ((p<h)%nat -> owner s p v n)).
 { destruct (A n (O (S h) ltac:(lia))) as [[-> [B X]]|[G W]].
   - destruct t as [|j];[lia|].
     destruct (source init env s j a v n L (proj1 C) ltac:(lia) V B X) as (p&P&G&Z).
     exists p. split;[lia|]. split;[exact G|].
     split;[intros r J;destruct (le_dec r a);[exact (proj1 (Z r ltac:(lia)))|apply O;lia]|
       intros _;exact (proj1 (Z p ltac:(lia)))].
   - exists h. split;[lia|]. split;[exact G|]. split;[intros;apply O;lia|lia]. }
 destruct Y as (p&P&(j&J&F&E)&U&W).
 assert (B:ready env s (S p) t).
 { intros r G. destruct (Nat.lt_ge_cases r a) as [Z|Z];[|apply R;lia].
   pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 (U (S r) ltac:(lia))))) as X.
   destruct (RobOrigin.back _ _ _ _ _ (prefix _ _ _ _ (S r) L ltac:(lia)) (proj1 X)) as [G0 [W0 _]]. exact (conj G0 W0). }
 pose proof (D p n j P J F E (U (S p) ltac:(lia)) W ltac:(intros;exact (proj2 (U (S(S p)) ltac:(lia)))) ltac:(intros;apply U;lia)) as Z.
 exact (PipelineHeldAg.impossible init env s t k v n i p L C ltac:(lia) V I H K B U
   (NpcDeepLdIqAgAnswer.port init env s t p j v k n L C ltac:(lia) ltac:(lia) B F E (U (S p) ltac:(lia)) Z)
   (proj2 Z)).
Qed.
End PipelineHeldPort.
