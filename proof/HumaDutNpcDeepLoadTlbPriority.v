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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqWrite HumaDutEdge HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray.
Import StqWrite LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutExLoadAgHistory.
From Huma Require Import HumaDutPipelineLoadPaStep HumaDutLdOwnerHistory.
From Huma Require Import HumaDutPipelineLoadPaHistory HumaDutNpcDeepLoadTlbBlocked
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLifetime
 HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdArrival HumaDutWbRobRetained
 HumaDutNpcDeepLdIqLsuTlMux HumaDutExLoadMux HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbPins HumaDutBus
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutLdOwnerShift HumaDutFrame HumaDutWbRobEdge.
From Huma Require Import HumaDutNpcDeepLoadTlbClass HumaDutNpcDeepLoadTlbOnce HumaDutNpcDeepLoadTlbSession
 HumaDutNpcDeepLoadTlbCross HumaDutNpcDeepLoadTlbOwner HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbOwner
 HumaDutNpcDeepStaTlbCompete HumaDutPipelineLoadPaWire HumaDutPtwNextDrob HumaDutRobDoneHistory.
Module NpcDeepLoadTlbPriority.
Import NpcDeepStaTlbLdArray NpcDeepStaTlbLdGate NpcDeepStaTlbPins WbRobRetained NpcDeepLoadTlbLane.
Lemma prior u st r:
 (u<4)%nat ->
 (forall l,(l<3)%nat -> NpcDeepStaTlbCompete.request st l ->
   Bus.pick st 7 (rob (NpcDeepStaTlbOwner.lane_at l))<>r) ->
 (forall l,(path_at u<l<18)%nat -> sent st l -> Bus.pick st 7 (rob (NpcDeepStaTlbLdArray.lane l))<>r) ->
 NpcDeepStaTlbOwner.avoids st r (firstn (6-u) lanes).
Proof.
 intros I A B x X.
 destruct u as [|u].
 { destruct X as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   exact (A 2%nat ltac:(lia)).
   exact (A 1%nat ltac:(lia)).
   exact (A 0%nat ltac:(lia)).
   exact (B 17%nat ltac:(unfold path_at;lia)).
   exact (B 16%nat ltac:(unfold path_at;lia)).
   exact (B 15%nat ltac:(unfold path_at;lia)). }
 destruct u as [|u].
 { destruct X as [<-|[<-|[<-|[<-|[<-|[]]]]]].
   exact (A 2%nat ltac:(lia)).
   exact (A 1%nat ltac:(lia)).
   exact (A 0%nat ltac:(lia)).
   exact (B 17%nat ltac:(unfold path_at;lia)).
   exact (B 16%nat ltac:(unfold path_at;lia)). }
 destruct u as [|u].
 { destruct X as [<-|[<-|[<-|[<-|[]]]]].
   exact (A 2%nat ltac:(lia)).
   exact (A 1%nat ltac:(lia)).
   exact (A 0%nat ltac:(lia)).
   exact (B 17%nat ltac:(unfold path_at;lia)). }
 destruct u as [|u].
 { destruct X as [<-|[<-|[<-|[]]]].
   exact (A 2%nat ltac:(lia)).
   exact (A 1%nat ltac:(lia)).
   exact (A 0%nat ltac:(lia)). }
 lia.
Qed.
Theorem unique init env s j k q h m n a p i u:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (k<=j)%nat -> 0<=q<64 -> ExLoadAgHistory.paired s k q (S h) a ->
 LdOwnerRead.index (fst(s k)) q=Z.of_nat n ->
 WbRobNonzero.allocated_lane s j n h m -> RobHistory.continuous env s (S h) j n ->
 PtwDrob.robno (fst(s j)) i=Z.of_nat n ->
 PipelineLoadPaHistory.last s q a k p -> (u<4)%nat ->
 PipelineLoadPaWire.winner (fst(s p)) q (path_at u) ->
 NpcDeepLoadTlbLane.valid (fst(s p)) (path_at u) ->
 NpcDeepLoadTlbOwner.unique s j i p u.
Proof.
 intros L N K Q [A [Y [G [Ac _]]]] X D C Id [R [Hp _]] U [Range [Tr Higher]] V.
 pose proof (prefix _ _ _ _ k L K) as Pk.
 pose proof (NpcDeepLoadTlbClass.owned _ _ _ _ _ _ _ Pk Q A X) as Kind.
 assert (Sta:forall t,(p<=t<j)%nat -> forall l,(l<3)%nat -> NpcDeepStaTlbCompete.request (fst(s t)) l ->
   Bus.pick (fst(s t)) 7 (rob (NpcDeepStaTlbOwner.lane_at l))<>Z.of_nat n).
 { intros t T l I. exact (NpcDeepLoadTlbCross.other _ _ _ _ _ _ t l L N (proj1(proj2(proj1 D))) C Kind ltac:(lia) I). }
 assert (Ld:forall t,(p<=t<j)%nat -> forall l,(14<=l<18)%nat -> (t=p -> (path_at u<l)%nat) ->
   sent (fst(s t)) l -> Bus.pick (fst(s t)) 7 (rob (NpcDeepStaTlbLdArray.lane l))<>Z.of_nat n).
 { intros t T l I B E Tag.
   destruct (NpcDeepLoadTlbSession.same _ _ _ _ _ _ _ _ _ t l L N K Q A X D ltac:(lia) I E Tag) as [Same Latest].
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t L ltac:(lia))) as [d H].
   pose proof (target _ _ l H I E) as Tr0. rewrite Same in Tr0.
   destruct (Nat.eq_dec t p) as [->|Ne].
   - rewrite (Higher l (conj (B eq_refl) (proj2 I))) in Tr0. discriminate.
   - exact (NpcDeepLoadTlbOnce.blocked _ _ _ t q (S h) a p l (prefix _ _ _ _ (S t) L ltac:(lia))
       ltac:(intros x y Z;apply N;lia) Q ltac:(lia) ltac:(lia) Latest Ac Hp I Tr0). }
 unfold NpcDeepLoadTlbOwner.unique. rewrite Id. split.
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [d H].
   pose proof (NpcDeepLoadTlbOwner.active _ _ _ H U V) as Act.
   destruct (NpcDeepStaTlbLdLive.active _ _ _ p _ (prefix _ _ _ _ (S p) L ltac:(lia))
     ltac:(intros x y Z;apply N;lia) ltac:(lia) Range Act) as (_&W&_).
   unfold NpcDeepLdIqLsuTlMux.target in Tr. apply andb_prop in Tr as [_ T0]. apply Z.eqb_eq in T0.
   change (row (fst(s p)) (path_at u)=q) in T0. rewrite T0 in W.
   unfold NpcDeepLoadTlbOwner.lane_at. rewrite W,<-X.
   assert (A0:LdOwnerHistory.latest s p q=Some (S h)).
   { apply LdOwnerHistory.most_recent. apply LdOwnerHistory.most_recent in A as (_&B&E). split;[lia|]. split;[exact B|intros;apply E;lia]. }
   change (fst (LdOwnerHistory.identity (fst(s p)) q)=fst (LdOwnerHistory.identity (fst(s k)) q)).
   rewrite (LdOwnerHistory.reconstructed _ _ _ _ _ Pk Q),(LdOwnerHistory.reconstructed _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) Q).
   unfold LdOwnerHistory.provenance. now rewrite A,A0.
 - split.
   + apply prior;[exact U|exact (Sta p ltac:(lia))|]. intros l T. unfold path_at in T. apply Ld;unfold path_at;lia.
   + intros t T x J. specialize (Sta t ltac:(lia)). specialize (Ld t ltac:(lia)).
     destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
     exact (Sta 2%nat ltac:(lia)).
     exact (Sta 1%nat ltac:(lia)).
     exact (Sta 0%nat ltac:(lia)).
     exact (Ld 17%nat ltac:(lia) ltac:(lia)).
     exact (Ld 16%nat ltac:(lia) ltac:(lia)).
     exact (Ld 15%nat ltac:(lia) ltac:(lia)).
     exact (Ld 14%nat ltac:(lia) ltac:(lia)).
Qed.
End NpcDeepLoadTlbPriority.
