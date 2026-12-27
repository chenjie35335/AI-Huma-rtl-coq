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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutRobDoneSpan
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPaidWindow
 HumaDutStqFastTypeQBKeep HumaDutStqFastTypeQRAge HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutWbRobEnqueue.
From Huma Require Import HumaDutCsrPathIqExit HumaDutCsrPathIqSurvive HumaDutCsrPathIqOrdered
 HumaDutStqFastTypeQBNoKill HumaDutRobDoneDispatch.
From Huma Require Import HumaDutCsrPathIqRetired HumaDutPipelineResident HumaDutNpcDeepLdIqLsuConsistent HumaDutCsrPathIqFault HumaDutCsrPathIqLoadResult HumaDutStateNextProducer HumaDutStateNextLocal HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutEdge HumaDutPriority HumaDutRobDoneProgress HumaDutRobDoneSpan HumaDutRobDonePhysical HumaDutRobDoneRecovery HumaDutRobDoneOccupancy HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqLsuAge HumaDutStqFastTypeQBHeldQuietRat HumaDutStqFastTypeQBHeldQuiet
 HumaDutNpcDeepLdIqVersion HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadMatch
 HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatFlow HumaDutCsrPathCompletion HumaDutStqDataVersion HumaDutExDivTrace
 HumaDutRobDoneSurvivor HumaDutWbRobNonzero HumaDutWbRobGeneration HumaDutStateNextLocal.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutNpcDeepTagMarked
 HumaDutPipelineCarryAge HumaDutCsrPathIqMoveIdle HumaDutNpcDeepLdIqLsuVersion
 HumaDutWbRobEdge HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldOnceEdge
 HumaDutCsrPathIqPairSource HumaDutCsrPathIqPairUnique HumaDutRobDoneOrigin HumaDutGuard.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOwner HumaDutStqFastHistory
 HumaDutStqFastTypeQBHeldWaiting HumaDutWbRobCommit HumaDutStqDataProducer HumaDutArbReplay.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutStqFastTypeQBHeldTime HumaDutArbResults.

From Huma Require Import HumaDutPipelineWakeEarly HumaDutPipelineWakeRecent
 HumaDutStqFastTypeQBWakeBroadcast HumaDutBus HumaDutReadZero HumaDutNpcDeepLdIqLsuPins
 HumaDutNpcDeepLdIqLsuWake HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadPackets
 HumaDutExLoadFinal HumaDutRobDoneIndex HumaDutStateNextProducer HumaDutStqFastTypeQBHeldBefore.
Module PipelineWakeFind.
Import StqFastTypeQBWakeStart StqFastTypeQBWakeBroadcast PipelineWakeEarly WbRobRetained.
Definition test (P:Prop):=P \/ ~P.
Lemma and_test P Q : test P -> test Q -> test (P /\ Q).
Proof. unfold test;tauto. Qed.
Lemma some_test k (P:nat->Prop): (forall n,test (P n)) -> test (exists n,(n<k)%nat /\ P n).
Proof.
 intros H. induction k as [|k IH].
 - right;intros [n [N _]];lia.
 - destruct (H k) as [A|A];[left;exists k;split;auto|].
   destruct IH as [(n&B&C)|X].
   + left;exists n;split;[lia|exact C].
   + right;intros (n&B&C). destruct (Nat.eq_dec n k) as [->|];[exact (A C)|apply X;exists n;split;[lia|exact C]].
Qed.
Lemma own s u v n:test (owner s u v n).
Proof.
 unfold owner,StqFastTypeQBHeldOnceEdge.has,StateNextLocal.reserved,StateNextLocal.active,StateNextLocal.in_window.
 repeat apply and_test;unfold test;try lia. destruct (Z.testbit _ _);intuition discriminate.
Qed.
Lemma throughout s p v n t:test (forall y,(p<y<=S t)%nat -> owner s y v n).
Proof.
 assert (H:forall l,test (forall y,(p<y<=l)%nat -> owner s y v n)).
 { induction l as [|l IH];[left;intros;lia|].
   destruct (le_dec (S l) p);[left;intros;lia|].
   destruct (own s (S l) v n) as [A|A];[|right;intro F;apply A;apply F;lia].
   destruct IH as [B|B];[left|right].
   - intros y Y. destruct (Nat.eq_dec y (S l)) as [->|];[exact A|apply B;lia].
   - intro F;apply B;intros;apply F;lia. }
 exact (H _).
Qed.
Definition pulse (s:nat->IFF) t v p n i :=
 (0<p)%nat /\ (i<4 \/ 14<=i)%nat /\
 flag (fst(s p)) (ReadZero.id (live (lane i)))=true /\
 Bus.pick (fst(s p)) 7 (tag (lane i))=v /\ owner s (S p) v n /\
 forall y,(p<y<=S t)%nat -> owner s y v n.
Definition triggered s t v k :=
 exists p,(p<k)%nat /\ exists n,(n<128)%nat /\ exists i,(i<18)%nat /\ pulse s t v p n i.
Lemma probe s t v k : test (triggered s t v k).
Proof.
 apply some_test;intro p;apply some_test;intro n;apply some_test;intro i.
 unfold pulse. repeat first [ apply own | apply throughout | apply and_test ];unfold test;try lia.
 destruct (flag _ _);intuition discriminate.
Qed.

Definition stamp (p i:nat) := if (i<?4)%nat then Nat.pred p else p.
Theorem selected init env s j t v p n i :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (S p<j)%nat -> DutTrace.signal (env (S p)) reset_n_id 1 1 ->
 (i<18)%nat -> pulse s t v p n i ->
 let u:=stamp p i in (0<u<=p)%nat /\ interval s u t v n /\
 exists z,StateNextProducer.mem_result (fst(s u)) n v z.
Proof.
 intros L N T R I (P&D&F&E&G&H).
 pose proof G as [[B Y] _]. assert (NZ:v<>0) by (rewrite <- Y;exact (proj2 B)).
 unfold stamp. destruct (i<?4)%nat eqn:U.
 - apply Nat.ltb_lt in U.
   destruct (PipelineWakeRecent.source init env s j p i v n L N ltac:(lia) R U E G)
      as (J&O&A&c&e&b&Pair&Hit&Route&Eq&_).
   split;[lia|]. split.
   + intros Z y W. destruct (Nat.eq_dec y (Nat.pred p)) as [->|];[exact A|].
     destruct (Nat.eq_dec y p) as [->|];[exact O|apply H;lia].
   + pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ Hit))) as V.
     unfold ExLoadPackets.chosen in V. rewrite Route in V. unfold ExLoadResponse.target_tag in V.
     destruct (ExLoadResponse.blocked _ _) eqn:Blk;[congruence|].
     exists (ExLoadFinal.response (fst(s(Nat.pred p))) c e),c,e,b.
     exact (conj Pair (conj Hit (conj Route (conj Blk (conj V (conj Eq eq_refl)))))).
 - apply Nat.ltb_ge in U.
   pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
   pose proof (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) B) as Power.
   destruct (NpcDeepLdIqLsuPins.elements i ltac:(lia)) as (w&c&e&Pair&W).
   pose proof (NpcDeepLdIqLsuWake.hit _ _ _ p v _ _ _ _ K Power NZ Pair W F E) as Hit.
   destruct (Frame.at_edge _ _ _ _ K) as [d H0].
   destruct (NpcDeepLdIqLsuWake.enabled _ _ _ _ _ _ H0 W F) as (Live&Grant&_).
   pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ Hit))) as T0.
   unfold ExLoadPackets.chosen,ExLoadPackets.route in T0. rewrite Grant in T0.
   unfold ExLoadResponse.target_tag in T0. destruct (ExLoadResponse.blocked _ _) eqn:Blk;[congruence|].
   set (m:=Z.to_nat (Bus.pick (fst(s p)) 7 (ExLoadResponse.number (fst(fst e))))).
   set (z:=ExLoadFinal.response (fst(s p)) c e).
   assert (M:StateNextProducer.mem_result (fst(s p)) m v z).
   { exists c,e,(fst(fst e)). split;[exact Pair|]. split;[exact Hit|].
     unfold ExLoadPackets.route. rewrite Grant. exact (conj eq_refl (conj Blk (conj T0 (conj eq_refl eq_refl)))). }
   destruct (StqFastTypeQBHeldOnceEdge.owner _ _ _ _ (CsrPathIqLoadMatch.issue _ _ _ _ p L N ltac:(lia))
     NZ (or_intror M)) as [A X].
   destruct (CsrPathIqPairUnique.next init env s j p m n L N ltac:(lia)
     (StqFastTypeQBHeldSeedOwner.rst _ _ Power) (StqFastTypeQBHeldSeedOwner.rst _ _ R) A B
     (eq_trans X (eq_sym Y))) as [Eq Rep].
   rewrite Eq in Rep,M. split;[lia|]. split;[|exists z;exact M].
   intros Z y Z0. destruct (Nat.eq_dec y p) as [->|];[|apply H;lia].
   destruct j as [|j];[lia|]. exact (earlier init env s j p v n L N ltac:(lia) G Rep).
Qed.
End PipelineWakeFind.
