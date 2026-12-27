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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqRatAlign HumaDutStqFastTypeQPlain
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutEdge HumaDutRobDoneSpan HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietRat HumaDutFrontRetired.

From Huma Require Import HumaDutStqFastTypeQBHeldQuiet HumaDutStqFastTypeQBOrder
 HumaDutNpcDeepTagUnited HumaDutPipelineCarryTracked HumaDutNpcDeepLdIqAgLock.
Import WbRobRetained StqDataVersion.

From Huma Require Import HumaDutPipelineCarryAge HumaDutPipelineJoint.
Module PipelineCarrySource.
Lemma saves init env s j i a b k r :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) a b ->
 (S a<k /\ S k<j)%nat -> 0<r<32 ->
 PipelineCarryTracked.saves s k (snd (version (fst(s j)) j i r)).
Proof.
 intros L N E I O T R n [[A Eq] _] M.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 assert (Reset:forall u,(k<=u<=j)%nat -> DutTrace.signal (env u) reset_n_id 1 1).
 { intros u U. destruct (Nat.eq_dec u j) as [->|];[exact (proj1 (proj2 E))|].
   exact (proj1 (proj1 (proj2 (proj1 O)) u ltac:(lia))). }
 refine (PipelineCarryAge.preserved init env s j k _ (S a) b n J
     ltac:(intros x X; apply D;lia) O T (Reset (S(S k)) ltac:(lia)) A _ M).
 intros d m G Y. destruct j as [|j];[lia|].
 destruct (Frame.at_edge _ _ _ _ J) as [e H].
 assert (Ret:CsrPathIqOrdered.retired s (S j) i)
  by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E)))]).
 rewrite <- (CsrPathIqRatAlign.version _ _ _ _ _ r J I R) in Eq.
 exact (StqFastTypeQBHeldQuietRat.clean_lane init env s (S(S j)) (S j) i a b k n
   L N P ltac:(lia) (fun u U=>StqFastTypeQBHeldQuiet.rst env u (Reset u U)) Ret O A
   ltac:(intros x y F;destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k J ltac:(lia)) G F) as [<- <-];
     unfold StqFastTypeQBOrder.younger in Y;lia)
   (S j) ltac:(lia) i r ltac:(lia) ltac:(intros;lia) R Eq).
Qed.
Theorem hold init env s j i a b k r :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) a b ->
 (S a<k /\ S k<j)%nat -> 0<r<32 ->
 let v:=snd (version (fst(s j)) j i r) in v<>0 -> NpcDeepLdIqAgLock.hold s k v.
Proof.
 intros L N E I O T R v V. exact (PipelineCarryTracked.hold init env s k v
  (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia)) (PipelineJoint.plain _ _ (S(S k)) N ltac:(lia)) ltac:(lia)
  (proj1 (proj1 (proj2 (proj1 O)) k ltac:(lia))) V (saves _ _ _ _ _ _ _ _ _ L N E I O T R)).
Qed.
End PipelineCarrySource.
