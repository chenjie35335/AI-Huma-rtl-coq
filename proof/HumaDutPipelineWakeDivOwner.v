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

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutStqFastTypeQBWakeBroadcast
 HumaDutReadZero HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutMatchDecodeBus HumaDutCsrPathRowIssue HumaDutStqFastTypeQBHeldDest
 HumaDutNpcDeepLdIqReturn HumaDutGprIqLayout HumaDutStqFastTypeQPlain HumaDutPipelineCoverage.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldLong
 HumaDutNpcDeepLifeWait HumaDutGuard HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineWakeDivIssue.
From Huma Require Import HumaDutPipelineWakeDivEarly HumaDutPipelineWakeDivMask HumaDutPipelineWakeDivAge.
Module PipelineWakeDivOwner.
Import MatchDecodeBus WbRobRetained Bus LoadLogic CsrPathRowIssue ReadZero.
Lemma detail init env s k p u b v :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 powered (env k)=true -> v<>0 -> PipelineWakeDivAge.history env s b k p u ->
 PipelineWakeDivIssue.dest (fst(s p)) u=v -> k=(p+16)%nat ->
 exists n,StqFastTypeQBWakeStart.owner s k v n /\
   tag (fst(s p)) u=Z.of_nat n /\ fresh s p u /\ unallocated s p k n.
Proof.
 intros L N R V H Eq Age.
 pose proof H as (K&A&G). pose proof A as (I&E&_).
 assert (U:(u<6)%nat) by lia.
 set (n:=Z.to_nat (tag (fst(s p)) u)).
 assert (X:(n<128)%nat /\ tag (fst(s p)) u=Z.of_nat n).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s p)) (GprIqLayout.arg u))) as B.
   change (0<=tag (fst(s p)) u<128) in B. unfold n. lia. }
 destruct X as [X Y].
 destruct (PipelineCoverage.combined _ _ _ _ L N) as [C [_ [P [O [D _]]]]].
 pose proof (PipelineJoint.sufficient _ _ _ _ L N C) as T.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L N T p n u ltac:(lia) X U E Y
    (proj1 (G p ltac:(lia))) ltac:(lia)) as [F [Liv W]].
 assert (Run:forall q,(p<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. pose proof (prefix _ _ _ _ q L ltac:(lia)) as Lq.
   exact (WbRobCommit.running _ _ _ _ Lq (NpcDeepLifeWait.power _ _ _ _ Lq (proj1 (G q Q)))). }
 pose proof (PipelineWakeDivEarly.singular _ _ _ _ p n u L N ltac:(lia) X A) as Single.
 assert (St:StqFastTypeQBHeldLong.start s k n u p) by (split;[lia|exact (conj E (conj Y Run))]).
 assert (Safe:StqFastTypeQBHeldSpan.protected s k n p).
 { intro q. induction q as [q IH] using lt_wf_ind. intro Q.
   split;[exact (proj1 (proj2 (G q ltac:(lia))))|].
   refine (PipelineWakeDivMask.survives _ _ _ _ _ _ _ q _ L X H Y F N P Q _).
   refine (proj1 (StqFastTypeQBHeldSpan.span _ _ _ q n u p (prefix _ _ _ _ q L ltac:(lia))
      ltac:(lia) X U _ F Liv W _ _ _ _)).
   - split;[lia|]. split;[exact E|]. split;[exact Y|]. intros;apply Run;lia.
   - intros r l Z. apply (D n X r l);lia.
   - intros r z t m Z. apply (O r z t m);lia.
   - intros r Z. apply (Single r);lia.
   - intros r Z. apply IH;lia. }
 destruct (StqFastTypeQBHeldSpan.span _ _ _ k n u p L K X U St F Liv W (D n X) O Single Safe) as [Un Z].
 destruct (Z R) as [Live B].
 assert (D0:recorded_tag (fst(s k)) n=v).
 { rewrite <-Eq. refine (StqFastTypeQBHeldDest.owner _ _ _ _ n p u L X _ Run).
   split;[lia|exact (conj U (conj E (conj Y (conj F Un))))]. }
 exists n. split;[|exact (conj Y (conj F Un))]. split;[|exact B]. split;[|exact D0]. split;[|rewrite D0;exact V].
 split;[exact X|]. split;[exact (StqFastTypeQBHeldWaiting.window _ _ _ _ _ L ltac:(lia) Live)|].
 intro Zero;rewrite Zero,Z.bits_0 in B;discriminate.
Qed.
Lemma carry init env s k p u b v :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 powered (env k)=true -> v<>0 -> PipelineWakeDivAge.history env s b k p u ->
 PipelineWakeDivIssue.dest (fst(s p)) u=v -> k=(p+16)%nat ->
 exists n,StqFastTypeQBWakeStart.owner s k v n.
Proof.
 intros L N R V H Eq Age. destruct (detail _ _ _ _ _ _ _ _ L N R V H Eq Age) as (n&X&_).
 now exists n.
Qed.
Import StqFastTypeQBWakeBroadcast.
Theorem owner init env s k i v :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k ->
 (0<k)%nat -> (i=6 \/ i=7)%nat -> powered (env k)=true -> v<>0 ->
 flag (fst(s k)) (id (live (lane i)))=true -> pick (fst(s k)) 7 (tag (lane i))=v ->
 exists n,StqFastTypeQBWakeStart.owner s k v n.
Proof.
 intros L N K I R V F E. destruct (PipelineWakeDivAge.issued _ _ _ _ _ _ L K I F E) as (p&u&b&H&A&Q).
 exact (carry _ _ _ _ _ _ _ _ L N R V H A Q).
Qed.
End PipelineWakeDivOwner.
