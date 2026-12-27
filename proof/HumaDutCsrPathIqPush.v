From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutStateNextStep.
From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneSpan.

From Huma Require Import HumaDutStateNextCondition.
From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth
 HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutSpecMap HumaDutStqFastTypeQBDSample
 HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionCurrent
 HumaDutCsrPathIqVersion HumaDutStateNextStep.
From Huma Require Import HumaDutCsrPathIqPredecessor.

From Huma Require Import HumaDutCsrPathIqCarry HumaDutCsrPathIqRollOrder HumaDutCsrPathIqPaid
 HumaDutCsrPathIqFault HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutCsrPathIqRollGap.
Module CsrPathIqPush.
Import CsrPathIqOrdered CsrPathIqSampled CsrPathIqVersionCurrent StqFastTypeQBOrder StateNextStep
 StateNextCondition CsrPathIqPredecessor StqFastTypeQBBirth.
Lemma extend_front init env s j h k i r a b d t:
 DutTrace.legal init env s j -> retired s j h -> frontier s k i -> (i<=8)%nat -> 0<r<32 ->
 ((j<k)%nat /\ flag (fst(s j)) 89879=false \/ j=k /\ (h<i)%nat) ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 StqFastTypeQBDSample.sampling env s a b d t ->
 running env k j -> CsrPathIqCarry.gap s j h k i r ->
 CsrPathIqVersion.linked env s j h r t b ->
 CsrPathIqVersion.linked env s k i r t (S b).
Proof.
 intros L A Ak I B C X T R G M.
 pose proof (CsrPathIqRollOrder.sampled _ _ _ _ _ _ _ _ _ L X T) as W.
 destruct (Frame.at_edge _ _ _ _ L) as [f H].
 assert (J:(h<8)%nat) by (pose proof (proj1 (RobSpan.spec _ _ H));destruct A;lia).
 assert (Y:younger j h k i) by (unfold younger;lia).
 destruct (SpecMap.hit (fst(s t)) r b) eqn:E.
 - assert (U:flag (fst(s j)) 89879=false \/ (S h<RobSpan.count (fst(s j)))%nat).
   { destruct C as [[_ P]|[-> N]];[left;exact P|right].
     destruct Ak;lia. }
   destruct (CsrPathIqFault.clean _ _ H h (proj2 A) U) as [IRQ F].
   pose proof (CsrPathIqPaid.writer _ _ _ _ _ _ _ _ _ _ L A B X T E IRQ F) as (_&_&V&_).
   apply (CsrPathIqVersion.bypass _ _ _ _ _ t (S b) b).
   + unfold prior. cbn [newest find]. now rewrite E.
   + exact (CsrPathIqCarry.latest env s j h k i r (proj1 A) J I Y R G t b V W).
 - assert (F:hit (fst(s j)) r h=false).
   { destruct (hit _ _ _) eqn:K;[|reflexivity].
     destruct (witness _ _ _ _ _ _ L (proj1 A) J B K) as (x&c&[_ [_ [_ D]]]&N).
     destruct (CsrPathIqRollGap.unique _ _ _ _ _ _ _ _ _ L W D) as [-> ->]. congruence. }
   apply (CsrPathIqCarry.next _ _ _ _ _ _ _ E).
   exact (CsrPathIqCarry.extend env s j h k i r (proj1 A) J I Y R G F t b M).
Qed.
Lemma extend init env s j h k i r a b d t:
 DutTrace.legal init env s j -> retired s j h -> retired s k i -> (i<=8)%nat -> 0<r<32 ->
 ((j<k)%nat /\ flag (fst(s j)) 89879=false \/ j=k /\ (h<i)%nat) ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 StqFastTypeQBDSample.sampling env s a b d t ->
 running env k j -> CsrPathIqCarry.gap s j h k i r ->
 CsrPathIqVersion.linked env s j h r t b ->
 CsrPathIqVersion.linked env s k i r t (S b).
Proof. intros. eapply (extend_front init env s j h k i r a b d t); eauto using arrived. Qed.
End CsrPathIqPush.
