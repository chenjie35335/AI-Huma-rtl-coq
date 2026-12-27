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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutEdge HumaDutStqFastTypeQBPaidResident HumaDutPriority.

From Huma Require Import HumaDutFrontRetired.

From Huma Require Import HumaDutStqFastTypeQBHeldQuiet HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth HumaDutNpcDeepLifeWindow
 HumaDutNpcDeepTagUnited HumaDutNpcDeepTagMarked HumaDutPipelineCarryTracked
 HumaDutCsrPathIqMoveIdle.
Import WbRobRetained StqDataVersion StqFastTypeQBBirth.

From Huma Require Import HumaDutPipelineCarryAge HumaDutPipelineCarrySource HumaDutPipelineJoint
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutRobDoneOrigin HumaDutNpcDeepLdIqAgAnswer.
Module PipelineCarryHistory.
Import StqFastTypeQBWakeStart StqFastTypeQBHeldQuiet.
Lemma before init env s j k h a m r v n :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 branch env s j r a m -> (0<k<=a /\ a<=h /\ S(S h)<=j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 ->
 (forall y,(k<=y<=S h)%nat -> owner s y v n) ->
 PipelineCarryTracked.saves s k v.
Proof.
 intros L N [C B] T EndP Chain x [[Res Tag] _] F.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia)) as K2.
 pose proof (DutEdge.previous _ _ _ _ K2) as K1.
 pose proof (DutEdge.previous _ _ _ _ K1) as K0.
 destruct (Chain k ltac:(lia)) as [[A D] _].
 pose proof (PipelineCarryAge.current _ _ (proj1 A)) as V.
 pose proof (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (Chain (S k) ltac:(lia)))))) as Y.
 pose proof (proj1 (RobOrigin.back _ _ _ _ _ K1 Y)) as R.
 pose proof (CsrPathIqPairUnique.unique init env s (S j) k n L N ltac:(lia) (rst _ _ R)
    (CsrPathIqPairSource.active env _ _ _ A) x (proj1 Res) (eq_trans Tag (eq_sym D))) as Eq. subst x.
 split.
 { intros z Z. destruct (Nat.eq_dec z k) as [->|].
   - exact (NpcDeepLifeWindow.occupied _ _ _ _ _ K1 ltac:(lia) (proj2 V) (proj1 V)).
   - replace z with (S k) by lia.
     exact (NpcDeepLifeWindow.occupied _ _ _ _ _ K2 ltac:(lia) (proj2 Y) (proj1 Y)). }
 destruct (Nat.lt_ge_cases k h) as [Small|Big].
 { exact (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (Chain (S(S k)) ltac:(lia)))))). }
 assert (a=k) by lia. subst a.
 destruct (CsrPathIqMoveIdle.original _ _ _ k n K0 ltac:(lia) A) as (d&b&p&fz&G&_).
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N))) as Dir.
 pose proof (NpcDeepTagMarked.source init env s (S k) (S d) n b K1 ltac:(intros y X;apply Dir;lia)
   ltac:(pose proof (proj1 (proj1 G));lia) (proj2 G)
   ltac:(intros z X;destruct (Nat.eq_dec z k) as [->|];
     [exact (NpcDeepLifeWindow.occupied _ _ _ _ _ K1 ltac:(lia) (proj2 V) (proj1 V))|apply (proj2 (proj2 (proj1 G)));lia]) Y) as Br.
 pose proof (StqFastTypeQBPaidResident.prior init env s (S k) n r (S d) b k m K1 Br
   (conj (CsrPathIqOrdered.truncate env s k (S k) j r ltac:(lia) C) B)
   ltac:(unfold StqFastTypeQBOrder.younger;pose proof (proj1 (proj1 G));lia)) as Lt.
 destruct (proj1 (proj2 C) (S k) ltac:(lia)) as [S1 [Flush Live]].
 assert (S2:DutTrace.signal (env (S(S k))) reset_n_id 1 1).
 { destruct (Nat.eq_dec (S(S k)) j) as [->|];[exact EndP|exact (proj1 (proj1 (proj2 C) (S(S k)) ltac:(lia)))]. }
 exact (proj1 (proj2 (PipelineCarryAge.advance init env s (S k) n r K2 ltac:(lia) S1 S2 Flush Live Y ltac:(lia) (or_intror F)))).
Qed.
Theorem held init env s j i t m h q r :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m ->
 (S t<=h /\ h<q /\ q<j)%nat -> 0<r<32 ->
 let v:=snd (version (fst(s j)) j i r) in v<>0 -> NpcDeepLdIqAgAnswer.held s h v q.
Proof.
 intros L N E I O T R v V p n P Z K.
 destruct (Nat.lt_ge_cases (S t) (S p)) as [After|Early].
 - exact (PipelineCarrySource.hold init env s j i t m (S p) r L N E I O ltac:(lia) R V).
 - pose proof (PipelineCarryAge.current _ _ (proj1 (proj1 (proj1 (Z (S(S p)) ltac:(lia)))))) as A.
   pose proof (proj1 (RobOrigin.back _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S p)) L ltac:(lia)) A)) as Run.
   exact (PipelineCarryTracked.hold init env s (S p) v (WbRobRetained.prefix _ _ _ _ (S(S(S p))) L ltac:(lia))
    (PipelineJoint.plain _ _ (S(S(S p))) N ltac:(lia)) ltac:(lia) Run V
    (before init env s j (S p) h (S t) m _ v n L N O ltac:(lia) (proj1 (proj2 E)) ltac:(intros;apply Z;lia))).
Qed.
End PipelineCarryHistory.
