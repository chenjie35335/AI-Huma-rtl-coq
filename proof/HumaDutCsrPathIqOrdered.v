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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutWbRobGeneration HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.

From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutCsrPathCompletion HumaDutNpcDeepTagOrder HumaDutStqFastTypeQRing
 HumaDutStqFastTypeQRAge HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBLaneOrder
 HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutRobDoneBase.
Module CsrPathIqOrdered.
Import StqFastTypeQBOrder StqFastTypeQRing WbRobRetained CsrPathIqVersionWriter.
Definition retired (s:nat->IFF) j i:=(0<j)%nat /\ (i<RobSpan.count (fst(s j)))%nat.
(* A consumer already at the head may still be waiting for its result.
   All strictly earlier lanes remain required to have retired. *)
Definition frontier (s:nat->IFF) j i:=(0<j)%nat /\
  ((i<RobSpan.count (fst(s j)))%nat \/ (i=O /\ 0<Done.count (fst(s j)))).
Lemma arrived s j i : retired s j i -> frontier s j i.
Proof. intros [J I]. exact (conj J (or_introl I)). Qed.
Lemma entry_front init env s j i :
 DutTrace.legal init env s j -> frontier s j i ->
 let st:=fst(s j) in let n:=RobPhysical.index st i in
 RobRecover.resident st n /\ age st n=Z.of_nat i.
Proof.
 intros L (J&I) st n. destruct j;[lia|].
 destruct (RobCapacity.on_trace _ _ _ _ L) as [V [U _]].
 unfold RobCapacity.valid,RobOccupancy.used in *. fold st in V,U,I.
 change n with (idx st (Z.of_nat i)).
 split;[|apply relative;lia]. split;[exact (proj1 (index _ _))|].
 exists (Z.of_nat i). split;[lia|]. exact (eq_sym (proj2 (index _ _))).
Qed.
Lemma entry init env s j i :
 DutTrace.legal init env s j -> retired s j i ->
 let st:=fst(s j) in let n:=RobPhysical.index st i in
 RobRecover.resident st n /\ age st n=Z.of_nat i.
Proof. intros. eapply (entry_front init env s j i); eauto using arrived. Qed.
Theorem source_generation_front init env s j i p m :
 DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 frontier s j i -> writer env s j i p m ->
 exists t r, WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m /\
   StqFastTypeQBDSample.sampling env s (S t) m r p.
Proof.
 intros L D A (t&r&T&P).
 destruct (WbRobGeneration.source _ _ _ _ _ L
    (RobHistory.resident_source _ _ _ _ _ L (proj1 A) D (proj1 (entry_front _ _ _ _ _ L A)))) as (u&l&Y).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ L Y)) as X.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L T X) as [-> ->].
 exists u,r. exact (conj Y P).
Qed.
Theorem source_generation init env s j i p m :
 DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 retired s j i -> writer env s j i p m ->
 exists t r, WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) i) t m /\
   StqFastTypeQBDSample.sampling env s (S t) m r p.
Proof. intros. eapply (source_generation_front init env s j i p m); eauto using arrived. Qed.
Lemma truncate env s a j k n : (a<j<=k)%nat ->
 RobHistory.continuous env s a k n -> RobHistory.continuous env s a j n.
Proof. intros B (_&F&D). split;[lia|]. split;intros p P;[apply F|apply D];lia. Qed.
Lemma dispatch_front init env s j h k i t m u l :
 DutTrace.legal init env s k -> younger j h k i -> retired s j h -> frontier s k i ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) h) t m ->
 WbRobGeneration.origin env s k (RobPhysical.index (fst(s k)) i) u l ->
 younger (S t) m (S u) l.
Proof.
 intros L Y A B X W. unfold younger in Y.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as P.
 pose proof (proj2 (entry _ _ _ _ _ P A)) as H.
 destruct Y as [Y|[-> J]].
 - destruct (Nat.lt_ge_cases (S u) j) as [D|D].
   + pose proof (truncate env s (S u) j k _ ltac:(lia) (proj1 W)) as Q.
     destruct (proj1 (proj2 (proj1 W)) j ltac:(lia)) as (T&F&R).
     destruct (StqFastTypeQRAge.advance _ _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia)) T F R) as (_&E&N).
     pose proof (proj2 A). unfold RobOccupancy.used in E.
     exact (NpcDeepTagOrder.ordered _ _ _ _ _ _ _ _ _ _ P X (conj Q (proj2 W)) ltac:(lia)).
   + left. pose proof (proj1 (proj1 X));lia.
 - pose proof (proj2 (entry_front _ _ _ _ _ L B)).
   exact (NpcDeepTagOrder.ordered _ _ _ _ _ _ _ _ _ _ L X W ltac:(lia)).
Qed.
Lemma dispatch init env s j h k i t m u l :
 DutTrace.legal init env s k -> younger j h k i -> retired s j h -> retired s k i ->
 WbRobGeneration.origin env s j (RobPhysical.index (fst(s j)) h) t m ->
 WbRobGeneration.origin env s k (RobPhysical.index (fst(s k)) i) u l ->
 younger (S t) m (S u) l.
Proof. intros. eapply (dispatch_front init env s j h k i t m u l); eauto using arrived. Qed.
Import StqFastTypeQBDSample MatchPipeEdge.
Lemma time env s a m r p : sampling env s a m r p -> rename_time env s a=Some r.
Proof.
 induction a as [|a IH];intros (B&P&Y&D&K&T);[lia|]. cbn [rename_time]. unfold MatchReplay.at_cycle.
 destruct (Nat.eq_dec p a) as [->|X];[now rewrite P,Y|].
 destruct (K a ltac:(lia)) as [U V]. rewrite U,V. apply IH.
 split;[lia|]. refine (conj P (conj Y (conj D (conj _ T)))). intros j J. apply K;lia.
Qed.
Lemma same_sample env s a b i m r u p :
 sampling env s a i r p -> sampling env s b m u p -> r=u.
Proof. intros (_&_&_&D&_) (_&_&_&E&_). congruence. Qed.
Lemma sample init env s a m b l r u p q :
 DutTrace.legal init env s b ->
 RobEnqueue.active (fst(s a)) m -> RobEnqueue.active (fst(s b)) l ->
 younger a m b l -> sampling env s a m r p -> sampling env s b l u q ->
 younger p m q l.
Proof.
 intros L A B Y D E. pose proof D as (P&R&T&_). pose proof E as (Q&_&_&_&F&_).
 unfold younger in *. assert (V:(p<=q)%nat).
 { destruct (Nat.le_gt_cases p q);[lia|]. pose proof (proj2 (F p ltac:(lia))). congruence. }
 destruct (Nat.eq_dec p q) as [->|N];[right|left;lia]. split;[reflexivity|].
 destruct Y as [Y|[_ Y]];[|exact Y].
 pose proof (same_sample _ _ _ _ _ _ _ _ _ D E) as W. subst u.
 exact (StqFastTypeQBLaneOrder.order _ _ _ _ _ _ _ _ L A B (time _ _ _ _ _ _ D) (time _ _ _ _ _ _ E) Y).
Qed.
Theorem earlier_front init env s j h k i p m q l :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 younger j h k i -> retired s j h -> frontier s k i ->
 writer env s j h p m -> writer env s k i q l ->
 younger p m q l.
Proof.
 intros L D Y A B G H.
 assert (T:(j<=k)%nat) by (unfold younger in Y;lia).
 destruct (source_generation _ _ _ _ _ _ _ (prefix _ _ _ _ _ L T)
   ltac:(intros a Z;apply D;lia) A G) as (t&r&X&P).
 destruct (source_generation_front _ _ _ _ _ _ _ L D B H) as (u&w&W&Q).
 pose proof (proj1 (proj1 W)) as U.
 exact (sample _ _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia))
   (proj1 (proj2 X)) (proj1 (proj2 W)) (dispatch_front _ _ _ _ _ _ _ _ _ _ _ L Y A B X W) P Q).
Qed.
Theorem earlier init env s j h k i p m q l :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 younger j h k i -> retired s j h -> retired s k i ->
 writer env s j h p m -> writer env s k i q l ->
 younger p m q l.
Proof. intros. eapply (earlier_front init env s j h k i p m q l); eauto using arrived. Qed.
End CsrPathIqOrdered.
