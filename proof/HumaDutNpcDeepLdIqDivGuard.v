From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutExDiv.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepMaskBase HumaDutStqFastTypeQBClear HumaDutNpcDeepLdIqLong.
From Huma Require Import HumaDutNpcDeepLdIqDeny.
From Huma Require Import HumaDutNpcDeepLdIqDivMask HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldCover HumaDutStqFastTypeQBHeldMaskSlow HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain.
Module NpcDeepLdIqDivGuard.
Import ExDiv WbRobRetained NpcDeepLdIqDeny NpcDeepLdIqDivMask NpcDeepLdIqLong StqFastTypeQBHeldLong.
Lemma carry init env s j b q p l :
 DutTrace.legal init env s j -> (q<p<j)%nat -> 0<=l<32 -> admitted s j q (lane b) ->
 (forall r,(q<=r<p)%nat -> flag (fst(s r)) PhysicalGuard.running=true) ->
 Z.testbit (initial_mask (fst(s q)) b) l=true ->
 (forall v,(q<=v<p)%nat -> StqFastTypeQBClear.cleared (fst(s v)) l=false) ->
 Z.testbit (bits (fst(s p)) b) l=true.
Proof.
 intros L P B [A D] R X Y.
 assert (S0:forall t,(q<t<=p)%nat -> Z.testbit (bits (fst(s t)) b) l=true).
 { intros t. induction t as [|t IH];intros T;[lia|].
   rewrite (step _ _ _ _ b _ (prefix _ _ _ _ (S t) L ltac:(lia)) B (R t ltac:(lia)) (Y t ltac:(lia))).
   destruct (Nat.eq_dec t q) as [->|M];[rewrite A;exact X|].
   rewrite (D t ltac:(lia)). apply IH;lia. }
 apply S0;lia.
Qed.
Lemma half init env s j n b k :
 DutTrace.legal init env s j -> (n<128)%nat ->
 chrono s j (port b) k -> start s j n (port b) k -> CsrPathRowIssue.fresh s k (port b) ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StqFastTypeQBHeldCover.guard s j n k.
Proof.
 intros L N [_ [(q&Q&Stage&M) W]] T F B P p R U _ _.
 assert (I:(port b<4)%nat) by (destruct b;cbn;lia).
 destruct (Nat.le_gt_cases p q) as [A|A].
 - exact (StqFastTypeQBHeldMaskSlow.safe _ _ _ _ _ _ _ _ p L N I T F B P Stage Q ltac:(lia) U).
 - assert (D:admitted s j q (lane b)) by (destruct b;exact M).
   assert (E:flag (fst(s(S p))) (id (busy (lane b)))=true) by (destruct b;exact (W p R)).
   destruct (NpcDeepLdIqDeny.alive _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) (checked b) (proj2 D p ltac:(lia)) E) as [V K].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
   destruct (NpcDeepLdIqDeny.clear _ _ H b V K) as [Z G].
   split;[exact Z|]. refine (NpcDeepMaskBase.retain d (fst(s p)) n (bits (fst(s p)) b) H _ G).
   intros Y x X. destruct (StqFastTypeQBHeldMaskSlow.read _ _ _ _ _ _ _ _ p L N I T F B P Stage Q ltac:(lia) U Y x X)
     as [Seed Free].
   refine (carry _ _ _ _ b q p _ L ltac:(lia) _ D _ Seed Free).
   + exact (proj1 (PhysicalPc.get _ _ H 236989 5 849 1017 ltac:(vm_compute;auto))).
   + intros r H0. exact (proj2 (proj2 (proj2 T)) r ltac:(lia)).
Qed.
Theorem safe init env s j n u k :
 DutTrace.legal init env s j -> (n<128)%nat -> (u=1%nat \/ u=3%nat) ->
 chrono s j u k -> start s j n u k -> CsrPathRowIssue.fresh s k u ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StqFastTypeQBHeldCover.guard s j n k.
Proof.
 intros L N [->| ->];[exact (half _ _ _ _ _ false k L N)|exact (half _ _ _ _ _ true k L N)].
Qed.
End NpcDeepLdIqDivGuard.
