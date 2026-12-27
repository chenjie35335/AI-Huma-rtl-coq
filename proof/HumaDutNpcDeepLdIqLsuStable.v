From Huma Require Import HumaDutCsrPathIqLoadMatch.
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
From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

Import WbRobRetained StqFastTypeQBHeldOnceEdge StateNextProducer.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedExclusive HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutStqFastTypeQBHeldTime HumaDutStqDataForward.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutEdge HumaDutArbProducer HumaDutArbIssue HumaDutArbResults
 HumaDutArbReplay HumaDutExLoadFinal HumaDutExLoadPaths HumaDutExLoadReplay
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutStqDataProducer HumaDutStqFastHistory
 HumaDutStqDataVersion HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqVersion HumaDutLoadCore
 HumaDutWbRobNonzero HumaDutPriority HumaDutRobDonePhysical HumaDutStqFastTypeQPlain
 HumaDutPipelineJoint HumaDutPipelinePending HumaDutWbRobCommit.
From Huma Require Import HumaDutNpcDeepLdIqAgSettled HumaDutNpcDeepLdIqFetch HumaDutStqFastGate.
From Huma Require Import HumaDutNpcDeepLdIqAluPast.
From Huma Require Import HumaDutNpcDeepLdIqLsuClaims HumaDutNpcDeepLdIqLsuGate HumaDutWbRobEdge HumaDutWbRobLoadFire HumaDutStqFastTypeQBWakeFuture HumaDutReadZero HumaDutExLoadResponse HumaDutExLoadPackets HumaDutBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutNpcDeepLdIqLsuCross.
Module NpcDeepLdIqLsuStable.
Import StqFastTypeQBHeldTime StqDataForward ArbReplay StqDataVersion LoadLogic.
Definition stable (s:nat->IFF) a k v h :=
 exists p n z,(a<=p<k)%nat /\ (int_result (fst(s p)) n v z \/
 (mem_result (fst(s p)) n v z /\
 (WbRobLoadFire.claims (fst(s p)) n \/
  ((forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) \/ NpcDeepLdIqLsuCross.safe s p k h n)))).
Lemma early s a k v h :
 (exists p n z,(a<=p<k)%nat /\ mem_result (fst(s p)) n v z /\
  forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) ->
 stable s a k v h.
Proof.
 intros (p&n&z&T&M&G). exists p,n,z. exact (conj T (or_intror (conj M (or_intror (or_introl G))))).
Qed.
Lemma immediate init env s a k v h p c e b :
 DutTrace.legal init env s p -> (a<=p<k)%nat -> v<>0 ->
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 ExLoadReplay.hit (fst(s p)) v c e=true ->
 ExLoadPackets.route (fst(s p)) c (fst e)=Some b ->
 flag (fst(s p)) (ReadZero.id (NpcDeepLdIqLsuGate.defer c))=false ->
 stable s a k v h.
Proof.
 intros L P NZ I H Y Z.
 pose proof (NpcDeepLdIqLsuGate.claims _ _ _ _ v c e b L I H Y Z) as W.
 pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ H))) as V.
 unfold ExLoadPackets.chosen in V. rewrite Y in V. unfold ExLoadResponse.target_tag in V.
 destruct (ExLoadResponse.blocked _ _) eqn:B;[congruence|].
 eexists p,_,_. split;[exact P|]. right. split;[|left;exact W].
 exists c,e,b. exact (conj I (conj H (conj Y (conj B (conj V (conj eq_refl eq_refl)))))).
Qed.
Theorem wake init env s a k v h p i :
 DutTrace.legal init env s p -> DutTrace.signal (env p) reset_n_id 1 1 ->
 (a<=p<k)%nat -> (14<=i<18)%nat -> v<>0 ->
 let st:=fst(s p) in let lane:=StqFastTypeQBWakeBroadcast.lane i in
 flag st (ReadZero.id (StqFastTypeQBWakeBroadcast.live lane))=true ->
 Bus.pick st 7 (StqFastTypeQBWakeBroadcast.tag lane)=v ->
 flag st (NpcDeepLdIqLsuPins.hold i)=false -> stable s a k v h.
Proof.
 intros L R P I NZ st lane Live Tag Clean.
 destruct (NpcDeepLdIqLsuPins.elements i I) as (r&c&e&M&W).
 pose proof (NpcDeepLdIqLsuWake.hit _ _ _ p v c e r i L R NZ M W Live Tag) as H.
 destruct (ExLoadPackets.route (fst(s p)) c (fst e)) as [b|] eqn:Y.
 - apply (immediate init env s a k v h p c e b L P NZ M H Y).
   rewrite (proj1 W). exact Clean.
 - pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ H))) as V.
   unfold ExLoadPackets.chosen in V. rewrite Y in V. congruence.
Qed.
Lemma speculative init env s a k v h p c e b :
 DutTrace.legal init env s p -> (a<=p<k)%nat -> v<>0 ->
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 ExLoadReplay.hit (fst(s p)) v c e=true ->
 ExLoadPackets.route (fst(s p)) c (fst e)=Some b ->
 NpcDeepLdIqLsuCross.safe s p k h (Z.to_nat (Bus.pick (fst(s p)) 7 (ExLoadResponse.number b))) ->
 stable s a k v h.
Proof.
 intros L P NZ I H Y Z.
 pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ H))) as V.
 unfold ExLoadPackets.chosen in V. rewrite Y in V. unfold ExLoadResponse.target_tag in V.
 destruct (ExLoadResponse.blocked _ _) eqn:B;[congruence|].
 exists p,(Z.to_nat (Bus.pick (fst(s p)) 7 (ExLoadResponse.number b))),(ExLoadFinal.response (fst(s p)) c e).
 split;[exact P|]. right. split;[|right;right;exact Z].
 exists c,e,b. exact (conj I (conj H (conj Y (conj B (conj V (conj eq_refl eq_refl)))))).
Qed.
Theorem replayed init env s a k v h p i :
 DutTrace.legal init env s p -> DutTrace.signal (env p) reset_n_id 1 1 ->
 (a<=p<k)%nat -> (14<=i<18)%nat -> v<>0 ->
 let st:=fst(s p) in let lane:=StqFastTypeQBWakeBroadcast.lane i in
 flag st (ReadZero.id (StqFastTypeQBWakeBroadcast.live lane))=true ->
 Bus.pick st 7 (StqFastTypeQBWakeBroadcast.tag lane)=v ->
 (forall n,(n<128)%nat -> NpcDeepLdIqLsuCross.safe s p k h n) -> stable s a k v h.
Proof.
 intros L R P I NZ st lane Live Tag Clean.
 destruct (NpcDeepLdIqLsuPins.elements i I) as (r&c&e&M&W).
 pose proof (NpcDeepLdIqLsuWake.hit _ _ _ p v c e r i L R NZ M W Live Tag) as H.
 destruct (ExLoadPackets.route (fst(s p)) c (fst e)) as [b|] eqn:Y.
 - apply (speculative init env s a k v h p c e b L P NZ M H Y).
   apply Clean. unfold ExLoadResponse.number,ExLoadResponse.part. destruct (ExLoadResponse.is_load _);apply StateNextProducer.slice.
 - pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ H))) as V.
   unfold ExLoadPackets.chosen in V. rewrite Y in V. congruence.
Qed.
Lemma present st v n z : mem_result st n v z -> In z (ExLoadReplay.results st v).
Proof.
 intros (c&e&b&M&H&_&_&_&_&<-). apply in_or_app. left.
 unfold ExLoadReplay.loads. revert M.
 generalize ExLoadFinal.sources. induction ExLoadPaths.channels as [|l ls IH];intros [|x xs];try contradiction.
 cbn [List.combine ExLoadReplay.outputs]. intros [M|M].
 - inversion M;subst. rewrite H;now left.
 - specialize (IH _ M). destruct (ExLoadReplay.hit st v l x);[now right|exact IH].
Qed.
Lemma by_time init env s h p v n z limit :
 DutTrace.legal init env s h -> covers env s h -> (0<p<h)%nat -> v<>0 ->
 DutTrace.signal (env p) reset_n_id 1 1 -> ready env s (S p) h -> quiet s (S p) h v ->
 mem_result (fst(s p)) n v z ->
 (limit<=h)%nat -> (forall u y,(p<=u<limit)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) ->
 forall u y,(p<=u<limit)%nat -> In y (ArbResults.results (fst(s u)) v) -> y=z.
Proof.
 intros L C T NZ R Y Q M Lim S0 u y U I.
 destruct (StateNextProducer.origin _ _ _ _ v y (prefix _ _ _ _ u L ltac:(lia)) NZ I) as [m B].
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ p n v z L C ltac:(lia) NZ
   (CsrPathIqLoadMatch.memory _ _ _ _ p v L (proj1 C) ltac:(lia) NZ) (or_intror M)) as H.
 pose proof (StqFastTypeQBHeldSeedOwner.match_at _ _ _ _ u m v y L C ltac:(lia) NZ
   (CsrPathIqLoadMatch.memory _ _ _ _ u v L (proj1 C) ltac:(lia) NZ) B) as G.
 assert (A:n=m /\ unallocated s p u m).
 { destruct (Nat.eq_dec p u) as [<-|K].
   - pose proof (StqFastTypeQBHeldSeedOwner.rst _ _ R) as D.
     destruct (CsrPathIqPairUnique.pair _ _ _ _ p p n m L (proj1 C) ltac:(lia) D D
       (CsrPathIqPairSource.active _ _ _ _ (proj1 H)) (CsrPathIqPairSource.active _ _ _ _ (proj1 G))
       (eq_trans (proj2 H) (eq_sym (proj2 G)))) as [-> W]. exact (conj eq_refl W).
   - pose proof (StqFastTypeQBHeldSeedOwner.pair _ _ _ _ (S p) p u m n v L C ltac:(lia) R Y Q H G) as D.
     now rewrite Nat.min_l,Nat.max_r in D by lia. }
 destruct A as [<- A]. destruct B as [B|B];[|exact (S0 _ _ U A B)].
 exfalso. refine (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ u p n v y z L C ltac:(lia) _ B M).
 now rewrite Nat.min_r,Nat.max_l by lia.
Qed.
Lemma repeated init env s h p v n z :
 DutTrace.legal init env s h -> covers env s h -> (0<p<h)%nat -> v<>0 ->
 DutTrace.signal (env p) reset_n_id 1 1 -> ready env s (S p) h -> quiet s (S p) h v ->
 mem_result (fst(s p)) n v z ->
 (forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) ->
 forall u y,(p<=u<h)%nat -> In y (ArbResults.results (fst(s u)) v) -> y=z.
Proof.
 intros L C P V R A Q M D. exact (by_time _ _ _ _ _ _ _ _ h L C P V R A Q M ltac:(lia) D).
Qed.
Lemma value s p v h z :
 (p<h)%nat -> StqFastHistory.active s p h ->
 In z (ArbResults.results (fst(s p)) v) ->
 (forall u y,(p<=u<h)%nat -> In y (ArbResults.results (fst(s u)) v) -> y=z) ->
 ArbReplay.replay s v h=z.
Proof.
 induction h as [|h IH];intros T A I U;[lia|].
 cbn [ArbReplay.replay]. unfold advance. rewrite (A (S h) ltac:(lia)).
 pose proof (fun y=>U h y ltac:(lia)) as D.
 destruct (ArbResults.results (fst(s h)) v) as [|x xs] eqn:W.
 - destruct (Nat.eq_dec p h) as [K|K];[exfalso;revert I;rewrite K,W;trivial|].
   apply IH;[lia|intros n Q;apply A;lia|exact I|intros n y Q;apply U;lia].
 - pose proof (ArbProducer.same_value (x::xs) z ltac:(discriminate) D) as J.
   cbn [ArbIssue.union] in J. now injection J.
Qed.

Lemma history init env s h p k v n z :
 DutTrace.legal init env s h -> covers env s h -> (0<p<k /\ k<h)%nat -> 0<v<128 ->
 ready env s p h -> StqFastHistory.active s p h -> quiet s (S p) h v ->
 mem_result (fst(s p)) n v z ->
 ((forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) \/ NpcDeepLdIqLsuCross.safe s p k h n) ->
 ArbReplay.replay s v k=ArbReplay.replay s v h.
Proof.
 intros H C T V R A Q M D.
 pose proof (prefix _ _ _ _ p H ltac:(lia)) as G.
 pose proof (present _ _ _ _ M) as Z0. rewrite <- (ExLoadReplay.replace_results _ _ _ _ v G) in Z0.
 enough (W:forall t,(k<=t<=h)%nat -> ArbReplay.replay s v k=ArbReplay.replay s v t) by (apply W;lia).
 intro t. induction t as [|t IH];[lia|]. intro U.
 destruct (Nat.eq_dec k (S t)) as [->|E];[reflexivity|].
 destruct (ArbResults.results (fst(s t)) v) as [|y ys] eqn:Y.
 - cbn [ArbReplay.replay]. unfold advance. rewrite (A (S t) ltac:(lia)),Y. apply IH;lia.
 - destruct (StateNextProducer.origin _ _ _ _ v y (prefix _ _ _ _ t H ltac:(lia)) ltac:(lia)
     ltac:(rewrite Y;now left)) as [m B].
   destruct (NpcDeepLdIqAgSettled.later init env s h p t v n z m y H C ltac:(lia) ltac:(lia)
       R Q (or_intror M) B) as [<- [Un [_ Load]]].
   assert (All:forall u y,(p<=u<S t)%nat -> In y (ArbResults.results (fst(s u)) v) -> y=z).
   { refine (by_time _ _ _ h p v n z (S t) H C ltac:(lia) ltac:(lia) (proj1 (R p ltac:(lia)))
      ltac:(intros u J;apply R;lia) Q M ltac:(lia) _).
     intros u x J Un' Load'. destruct D as [D|D].
     + exact (D u x ltac:(lia) Un' Load').
     + exact (NpcDeepLdIqLsuCross.prior _ _ _ h p k t n v z y H (proj1 C) ltac:(lia)
           Un M Load D u x ltac:(lia) Load'). }
   transitivity z;[|symmetry];apply (value s p);try lia;try exact Z0.
   all:try (intros u J;apply A;lia).
   all:intros u x J;apply All;lia.
Qed.
Theorem bypass init env s t p k v n z :
 DutTrace.legal init env s t -> covers env s t -> (0<p<k /\ k<t)%nat -> v<>0 ->
 ready env s p t -> quiet s (S p) t v ->
 StateNextProducer.issued (fst(s p)) n v z -> fast (fst(s k)) v=false.
Proof.
 intros L C T V R Q M.
 exact (NpcDeepLdIqAgSettled.miss init env s t p k v n z L C T V R Q M
   (NpcDeepLdIqAluPast.locked init env s t p k v n z L C T V R Q M)).
Qed.
Lemma transfer init env s a k v h :
 DutTrace.legal init env s (S h) -> covers env s h -> (0<a<k /\ k<h)%nat -> 0<v<128 ->
 ready env s a h -> StqFastHistory.active s a h -> quiet s (S a) h v ->
 stable s a k v h -> NpcDeepLdIqNetworks.read (fst(s k)) v=ArbReplay.replay s v h.
Proof.
 intros L C T V R A Q (p&n&z&P&Case).
 pose proof (DutEdge.previous _ _ _ _ L) as H.
 assert (M:StateNextProducer.issued (fst(s p)) n v z) by (destruct Case as [B|[B _]];[left|right];exact B).
 assert (F:fast (fst(s k)) v=false).
 { exact (bypass init env s h p k v n z H C ltac:(lia) ltac:(lia)
     ltac:(intros u U;apply R;lia) ltac:(intros u U;apply Q;lia) M). }
 assert (J0:(int_result (fst(s p)) n v z \/ WbRobLoadFire.claims (fst(s p)) n) \/
    mem_result (fst(s p)) n v z /\
    ((forall u y,(p<=u<h)%nat -> unallocated s p u n -> mem_result (fst(s u)) n v y -> y=z) \/ NpcDeepLdIqLsuCross.safe s p k h n)).
 { destruct Case as [B|[B [D|D]]];[left;left|left;right|right;split];assumption. }
 clear Case. destruct J0 as [B|[B D]].
 { assert (One:once s k v h).
   { split;[|congruence]. intros u U (m&y&J).
     destruct (NpcDeepLdIqAgSettled.later init env s h p u v n z m y H C ltac:(lia) ltac:(lia)
       ltac:(intros b W;apply R;lia) ltac:(intros b W;apply Q;lia) M J) as [-> [Un [Load _]]].
     exfalso. destruct B as [B|B].
     - exact (StqFastTypeQBHeldSeedExclusive.memory _ _ _ _ p p m v z z H C ltac:(lia)
         ltac:(intros b W;lia) B Load).
     - pose proof (NpcDeepLdIqLsuClaims.ready _ _ _ _ m (prefix _ _ _ _ (S p) H ltac:(lia))
         (StateNextProducer.bound _ _ _ _ M) (Un p ltac:(lia)) B) as W.
       unfold WbRobEdge.ready in W. rewrite (StqFastTypeQBWakeFuture.step _ _ _ _ u (S p) _ _ _ H C
          ltac:(lia) ltac:(intros j X;apply Un;lia) J) in W. discriminate. }
   refine (NpcDeepLdIqFetch.effective init env s k v h L ltac:(lia) V
      ltac:(intros u U;apply A;lia) ltac:(intros u U;apply R;lia) One _).
   intros i I Hit _. exfalso. apply (proj2 (not_true_iff_false _) F).
   apply existsb_exists. exists (StqFastGate.feed i).
   split;[apply nth_In;exact (proj2 I)|exact Hit]. }
 clear M. rename B into M.
 pose proof (prefix _ _ _ _ (S k) H ltac:(lia)) as K.
 unfold NpcDeepLdIqNetworks.read.
 rewrite <- StqDataProducer.forward_value,<- (StqDataProducer.edge _ _ _ _ v K (proj1 (R k ltac:(lia))) ltac:(lia)),
   (StqDataProducer.history _ _ _ _ _ K V).
 unfold StqDataProducer.from_sources. rewrite F.
 exact (history _ _ _ h p k v n z H C ltac:(lia) V ltac:(intros u J;apply R;lia)
   ltac:(intros u J;apply A;lia) ltac:(intros u J;apply Q;lia) M D).
Qed.
Theorem read init env s j i t m k r :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 0<r<32 -> (S t<k)%nat ->
 let v:=version (fst(s j)) j i r in
 (k<fst v)%nat -> 0<snd v<128 -> stable s (S t) k (snd v) (fst v) ->
 NpcDeepLdIqNetworks.read (fst(s k)) (snd v)=fetch s v.
Proof.
 intros L E I N D R K v P V X.
 pose proof (bounded (fst(s j)) j i r) as J. fold v in J.
 pose proof (prefix _ _ _ _ (S (fst v)) L ltac:(lia)) as U.
 pose proof (DutEdge.previous _ _ _ _ U) as T.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ T (PipelineJoint.plain _ _ (fst v) N ltac:(lia)))) as Cov.
 unfold fetch. rewrite (proj2 (Z.eqb_neq (snd v) 0) ltac:(lia)).
 apply (transfer init env s (S t) k (snd v) (fst v) U Cov ltac:(lia) V).
 - intros u B. pose proof (NpcDeepLdIqVersion.generation init env s j i t m L E I N D) as G.
   destruct (proj1 (proj2 (proj1 G)) u ltac:(lia)) as [Z [F _]]. exact (conj Z F).
 - intros u B. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ u T ltac:(lia))).
   exact (NpcDeepLdIqVersion.power init env s j i t m L E I N D u ltac:(lia)).
 - exact (NpcDeepLdIqVersion.quiet init env s j i t m L E I N D (S(S t)) r R ltac:(lia)).
 - exact X.
Qed.
End NpcDeepLdIqLsuStable.
