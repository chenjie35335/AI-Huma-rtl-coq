From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory.
From Huma Require Import HumaDutArbResults HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive
 HumaDutStqDataTag.
Import LoadLogic.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastHistory
 HumaDutStateNextProducer HumaDutCsrPathPendingSource HumaDutArbProducer
 HumaDutStqFastTypeQBDProducer.

From Huma Require Import HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldGrant
 HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBHeldData HumaDutStqFastGate
 HumaDutStqDataLive HumaDutWbRobCommit HumaDutArbInteger HumaDutArbReplay HumaDutStqDataPath HumaDutBus.

From Huma Require Import HumaDutStqFastTypeQBHeldOnceSlot HumaDutStqFastTypeQBHeldTime
 HumaDutStqFastTypeQBHeldLocked HumaDutStqFastTypeQBHeldWideTime HumaDutRobDoneHistory.
Module StqFastTypeQBHeldOnceIssued.
Import StqFastTypeQBFwdRoute StqFastHistory StqFastTypeQBFwdTime StqFastGate
 StqDataPath Bus StqFastTypeQBHeldTime StqFastTypeQBHeldWideTime.
Lemma issue init env s k a t :
 DutTrace.legal init env s t -> (k<t)%nat -> ready env s k t -> pressure s k a t ->
 fast (fst(s k)) a=true ->
 exists q,(k<=q<=S k /\ q<t)%nat /\ busy (fst(s q)) a.
Proof.
 intros L B R P F. unfold fast in F. apply existsb_exists in F as (c&M&G).
 apply In_nth with (d:=Producer None (Tap 0 1 None 0 0) None) in M as [i [N E]].
 change (feed i=c) in E. subst c. change (i<27)%nat in N.
 assert (I:(4<=i)%nat).
 { do 4 (destruct i as [|i];[discriminate G|]). lia. }
 assert (X:exists q,(k<=q<=S k /\ q<t)%nat /\ priority (fst(s q)) i /\
    StqDataMerge.hit (fst(s q)) a (feed i)=true).
 { destruct (StqFastTypeQBHeldLocked.decide (fst(s k)) i) as [Y|D].
   - exists k. split;[lia|auto].
   - destruct (P i ltac:(lia) G D) as [T C].
     destruct (retry _ _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S k)) L ltac:(lia))
       (fun p Y=> R p ltac:(lia)) G D C) as [A [Q _]].
     exists (S k). split;[lia|auto]. }
 destruct X as (q&Y&V&H). exists q. split;[exact Y|].
 destruct (R q ltac:(lia)) as [U Z].
 pose proof (StqDataTag.prefix _ _ _ _ q L ltac:(lia)) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d D].
 exact (occupied _ _ _ _ D (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
   (WbRobCommit.running _ _ _ _ Q U) Z N V H) H).
Qed.
Theorem reduce init env s k a t :
 DutTrace.legal init env s t -> RobHistory.redirects env s t -> (k<t)%nat -> a<>0 ->
 ready env s k t -> pressure s k a t -> StqFastTypeQBHeldOnceSlot.source s k a t ->
 once s k a t.
Proof.
 intros L D B N R P X. pose proof (StqFastTypeQBHeldOnceSlot.exclusive _ _ _ _ _ _ L D X) as E.
 destruct (fast (fst(s k)) a) eqn:F.
 - destruct (issue _ _ _ _ _ _ L B R P F) as (q&Y&G). split.
   + intros p M V. assert (A:p=q).
     { destruct (Nat.lt_trichotomy p q) as [J|[J|J]];[|exact J|];exfalso.
       - exact (E p q ltac:(lia) V G).
       - exact (E q p ltac:(lia) G V). }
     subst p. split;[exact F|]. split.
     * exact (StqFastTypeQBHeldOnceSlot.solo _ _ _ _ _ _ L D X q Y G).
     * intros y Z. exact (E q y ltac:(lia) G).
   + intros _ p A Q. exact (E p q ltac:(lia) Q G).
 - split;[|congruence]. intros p M (n&z&J).
   destruct (StqFastTypeQBHeldOnceSlot.unique _ _ _ _ _ _ L D X p n z M J) as [_ [K _]].
   congruence.
Qed.

End StqFastTypeQBHeldOnceIssued.
