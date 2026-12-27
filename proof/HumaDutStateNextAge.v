From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
Module StateNextAge.
Import StateNextTimeline StateNextCondition StateNextStep StateNextOwner WbRobRetained.
Lemma quiet_running env snapshots r m k p :
  quiet env snapshots r m k -> (m<p<=k)%nat ->
  word (env p) reset_n_id = 1.
Proof.
  intros Q B. specialize (Q p B). unfold rename_event in Q.
  destruct (word (env p) reset_n_id =? 1) eqn:E;[now apply Z.eqb_eq|discriminate].
Qed.
Lemma after_commit start env snapshots r m k :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  quiet env snapshots r m k -> (m<=k)%nat -> DutTrace.signal (env (S m)) reset_n_id 1 1.
Proof.
  intros L R Q B. destruct (Nat.eq_dec m k);[now subst|].
  pose proof (quiet_running _ _ _ _ _ (S m) Q ltac:(lia)) as E.
  destruct (DutInput.at_edge _ _ _ _ (prefix _ _ _ _ (S m) L ltac:(lia))) as [d [H [A D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [Z V]].
  change (sfind reset_n_id (env (S m)) = value 1 z) in V.
  unfold word in E. rewrite V in E. change (z=1) in E. subst z. exact (conj Z V).
Qed.
Lemma complete start env snapshots m r a n :
  DutTrace.legal start env snapshots (S m) ->
  DutTrace.signal (env m) reset_n_id 1 1 ->
  DutTrace.signal (env (S m)) reset_n_id 1 1 ->
  retired snapshots m r a n -> RobIndex.phy_pending (fst (snapshots m)) n = 0.
Proof.
  intros L R U [i [W [I [_ <-]]]].
  apply find_some in W as [_ T]. unfold hit in T. apply andb_true_iff in T as [D _].
  rewrite (RobFlags.on_trace _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I) in D.
  unfold RobFlags.allowed,RobFlags.retire in D.
  repeat rewrite andb_true_iff in D.
  destruct D as [[[[[[V _] _] IRQ] _] _] _].
  apply negb_true_iff in IRQ. apply Z.eqb_eq in V.
  pose proof (RobPhysical.event _ _ _ _ i L (conj U (conj R V))) as [_ [_ [_ P]]].
  exact (proj2 (proj2 (P i (Nat.le_refl _))) IRQ).
Qed.
Lemma reset_zero start env snapshots m n :
  DutTrace.legal start env snapshots (S m) -> DutTrace.signal (env m) reset_n_id 1 0 ->
  (n<128)%nat -> recorded_tag (fst (snapshots (S m))) n = 0.
Proof.
  intros L [_ R] N.
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A _]]].
  destruct (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) R)) as [_ Off].
  assert (F : flag (fst (snapshots m)) PhysicalGuard.running = false)
    by (unfold flag,word;rewrite Off;reflexivity).
  destruct (WbRobEdge.replaced (fst (snapshots m)) n) eqn:E.
  - rewrite (WbRobAlloc.capture _ _ _ _ n L N E),F. reflexivity.
  - rewrite (WbRobTag.capture _ _ _ _ n L N E),F. reflexivity.
Qed.
Lemma earlier snapshots k n a t m :
  owner snapshots k n a t -> (S (S t)<=m<=k)%nat -> owner snapshots m n a t.
Proof.
  intros [u [[[T [A Q]] C] [I [V H]]]] B.
  exists u. split.
  - split;[split;[lia|split;[exact A|intros i J;apply Q;lia]]|exact C].
  - split;[exact I|]. split;[exact V|intros i J;apply H;lia].
Qed.

(* Distinguish allocation epochs even if the circular ROB index wraps. *)
Inductive risk (env:nat->State) (s:nat->IFF) (r a:Z) (k n:nat) : Prop :=
| wrong_tag :
    recorded_tag (fst (s k)) n <> a -> risk env s r a k n
| reset_alias m t :
    DutTrace.signal (env m) reset_n_id 1 0 -> a=r -> quiet env s r m k ->
    (S m < S (S t) <= k)%nat -> owner s k n a t -> risk env s r a k n
| late m t :
    (m<=k)%nat -> quiet env s r m k -> retired s m r a n ->
    owner s m n a t -> owner s k n a t ->
    RobIndex.phy_pending (fst (s m)) n = 0 ->
    (forall p, (m<=p<=k)%nat -> WbRobEdge.ready (fst (s p)) n) ->
    risk env s r a k n
| same_tag m n' t t' :
    (m<=k)%nat -> quiet env s r m k -> retired s m r a n' ->
    n<>n' -> owner s m n' a t' -> owner s m n a t -> owner s k n a t ->
    risk env s r a k n
| reused m n' t t' :
    (m < S (S t) <= k)%nat -> quiet env s r m k -> retired s m r a n' ->
    owner s m n' a t' -> owner s k n a t -> risk env s r a k n.
Lemma classify start env snapshots k r a n :
  DutTrace.legal start env snapshots (S k) ->
  DutTrace.signal (env k) reset_n_id 1 1 -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  (n<128)%nat -> a<>0 -> provenance env snapshots r k a ->
  risk env snapshots r a k n.
Proof.
  intros L R U N NZ [m [B [Q O]]].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  assert (K:(0<k)%nat).
  { destruct k;[|lia]. destruct P as (b & i & o & t & _ & _ & _ & _ & _ & T & _).
    discriminate (Retire.unique _ _ _ _ _ T R). }
  destruct (Z.eq_dec (recorded_tag (fst (snapshots k)) n) a) as [E|D];[|now constructor].
  destruct (recorded _ _ _ _ _ _ P K N E NZ) as [t T].
  pose proof T as [u [[[Age [Alloc Keep]] C] [InU [Tag Range]]]].
  pose proof (prefix _ _ _ _ (S m) L ltac:(lia)) as M.
  destruct O as [[Reset Same]|[Run [n' [t' [N' [Ret Old]]]]]].
  - assert (J:(m<k)%nat).
    { destruct (Nat.eq_dec m k);[subst m;discriminate (Retire.unique _ _ _ _ _ Reset R)|lia]. }
    assert (A:(S m < S (S t))%nat).
    { destruct (Nat.lt_ge_cases (S m) (S (S t)));[assumption|].
      pose proof (reset_zero _ _ _ _ _ M Reset N) as F.
      rewrite (Range (S m) ltac:(lia)) in F. contradiction. }
    exact (reset_alias _ _ _ _ _ _ m t Reset Same Q (conj A Age) T).
  - destruct (Nat.lt_ge_cases m (S (S t))) as [New|Past].
    + exact (reused _ _ _ _ _ _ m n' t t' (conj New Age) Q Ret Old T).
    + pose proof (earlier _ _ _ _ _ _ T (conj Past B)) as Then.
      destruct (Nat.eq_dec n n') as [Same|Diff].
      * subst n'. pose proof Old as [v [V _]].
        pose proof Then as [v' [V' _]].
        destruct (WbRobSource.unique _ _ _ _ _ _ _ V V') as [J _]. subst t'.
        pose proof (complete _ _ _ _ _ _ _ M Run (after_commit _ _ _ _ _ _ L U Q B) Ret) as Zero.
        refine (late _ _ _ _ _ _ m t B Q Ret Old T Zero _).
        apply (preserve _ _ _ _ _ _ P B N).
        -- intros p H. apply Keep. lia.
        -- unfold WbRobEdge.ready. rewrite Zero. reflexivity.
      * exact (same_tag _ _ _ _ _ _ m n' t t' B Q Ret Diff Old Then T).
Qed.

(* The data check keeps the exact wired-OR semantics for multiple issuers.
   A single differing producer is necessary, though its bits can be masked
   by another producer. *)
Definition collision env (snapshots:nat->IFF) k :=
  exists r n z, 0<r<32 /\ winner (fst (snapshots (S k))) r = None /\
  let a := last_tag env snapshots r k in let st := fst (snapshots k) in
  let old := ArbReplay.replay snapshots a k in
  a<>0 /\ StateNextProducer.issued st n a z /\ z<>old /\
  risk env snapshots r a k n /\
  In z (ArbResults.results st a) /\ old <> fold_right Z.lor 0 (ArbResults.results st a).
Lemma collision_iff start env snapshots k :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env (S k)) reset_n_id 1 1 ->
  (stale env snapshots k <-> collision env snapshots k).
Proof.
  intros L U. pose proof (DutEdge.previous _ _ _ _ L) as P.
  split.
  - intro S0. pose proof (StateNextVisible.live _ _ _ _ P S0) as R.
    destruct S0 as [r [B [W [A [N D]]]]].
    destruct (StateNextProducer.changed _ _ N D) as [z [I Z]].
    destruct (StateNextProducer.origin _ _ _ _ _ _ P A I) as [n Sent].
    pose proof (StateNextProducer.bound _ _ _ _ Sent) as Limit.
    pose proof (classify _ _ _ _ _ _ _ L R U Limit A (history _ _ _ _ _ P A)) as K.
    exists r,n,z. exact (conj B (conj W (conj A (conj Sent (conj Z (conj K (conj I D))))))).
  - intros (r & n & z & B & W & A & _ & _ & _ & I & D).
    exists r. split;[exact B|]. split;[exact W|]. split;[exact A|]. split;[|exact D].
    intro T. rewrite T in I. contradiction.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 112 assert_ports (0,0)) <->
  (DutTrace.signal (env j) reset_n_id 1 1 ->
    forall t, S (S (S t)) = j -> DutTrace.signal (env (S (S t))) reset_n_id 1 1 ->
      DutTrace.signal (env (S t)) reset_n_id 1 1 ->
      flag (fst (snapshots (S t))) 89879 = false -> ~ collision env snapshots (S t)).
Proof.
  intro L. rewrite (StateNextVisible.on_trace _ _ _ _ L).
  split;intros F R t E U V G D;subst j;apply (F R t eq_refl U V G).
  - exact (proj2 (collision_iff _ _ _ _ (DutEdge.previous _ _ _ _ L) U) D).
  - exact (proj1 (collision_iff _ _ _ _ (DutEdge.previous _ _ _ _ L) U) D).
Qed.
End StateNextAge.
