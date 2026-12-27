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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneSpan.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth
 HumaDutStqFastTypeQBLaneOrder HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionCurrent
 HumaDutCsrPathIqVersion HumaDutSpecAnchor HumaDutSpecTimeline.
From Huma Require Import HumaDutCsrPathMarkerOrigin HumaDutStqFastTypeQBNoKill
 HumaDutStqFastTypeQBLaneOrder HumaDutStateNextRetiredTag.
From Huma Require Import HumaDutCsrPathIqPrefix HumaDutCsrPathIqVersionRestore.
From Huma Require Import HumaDutCsrPathIqRollOrder HumaDutStqFastTypeQBBirth
 HumaDutCsrPathIqCheckpoint HumaDutCsrPathIqRollExit HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutCsrPathIqRollGap.
From Huma Require Import HumaDutCsrPathIqPush.
Module CsrPathIqRecovery.
Import CsrPathIqOrdered CsrPathIqVersionWriter CsrPathIqSampled CsrPathIqVersionCurrent
 StqFastTypeQBOrder CsrPathIqPrefix StqFastTypeQBBirth.
Lemma survives_front init env s k i p m r q:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 writer env s k i p m -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 exists u, (q<u)%nat /\ StqFastTypeQBNoKill.safe env s (S q) u /\
 branch env s k (RobPhysical.index (fst(s k)) i) u m.
Proof.
 intros L D A W [Q T].
 destruct (source_generation_front _ _ _ _ _ _ _ L D A W) as (t&d&G&P).
 pose proof (proj1 (proj1 G)) as U. pose proof (proj1 (proj2 G)) as V.
 pose proof P as (Z&H&J&_&F&_).
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 exists (S t). split;[lia|]. split;[|exact G].
 intros x K. destruct (Nat.lt_ge_cases x p).
 - specialize (T x ltac:(lia)). unfold SpecTimeline.event in T.
   destruct (flag _ PhysicalGuard.running) eqn:C;[|discriminate].
   destruct (flag _ 89879) eqn:N;[discriminate|].
   destruct (flag _ 236994) eqn:E;[discriminate|].
   exact (conj (CsrPathMarkerOrigin.powered _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia)) C) (conj N E)).
 - split.
   + destruct (Nat.eq_dec x p) as [->|];[exact H|exact (proj1 (F x ltac:(lia)))].
   + exact (CsrPathIqPrefix.before init env s p t m Lt (proj1 V)
       (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ Lt V)
       ltac:(lia) ltac:(intros;apply F;lia) x ltac:(lia)).
Qed.
Lemma survives init env s k i p m r q:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 exists u, (q<u)%nat /\ StqFastTypeQBNoKill.safe env s (S q) u /\
 branch env s k (RobPhysical.index (fst(s k)) i) u m.
Proof. intros. eapply (survives_front init env s k i p m r q); eauto using arrived. Qed.
Theorem restore_front init env s k i p m r q :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 frontier s k i -> writer env s k i p m -> (i<=8)%nat -> 0<r<32 ->
 (forall t,(t<p)%nat -> forall j h b,(j<=k)%nat -> retired s j h -> (h<=8)%nat ->
   writer env s j h t b -> CsrPathIqVersion.linked env s j h r t b) ->
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 exists t l,CsrPathIqVersionRestore.saved env s q t l /\ CsrPathIqVersion.linked env s k i r t (8-l)%nat.
Proof.
 intros L D N P A W I B IH Y T R F X.
 pose proof (proj1 (CsrPathIqSampled.active_front _ _ _ _ _ _ _ L D A W)) as Pos.
 pose proof (proj1 T) as Q.
 pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
 pose proof (DutEdge.previous _ _ _ _ Lq) as L0.
 assert (J:(0<q)%nat) by (destruct q;[rewrite (SpecTimeline.at_zero _ _ _ L0) in R;discriminate|lia]).
 pose proof (StateNextRetiredTag.run _ _ _ _ L0 (CsrPathMarkerOrigin.powered _ _ _ _ L0 R)) as Pow.
 destruct (CsrPathIqCheckpoint.saved _ _ _ _ Lq ltac:(intros x h Z;apply N;lia)
   ltac:(intros x Z;apply P;lia) J Pow X) as (a&b&d&t&Br&Sa&Save).
 destruct (survives_front _ _ _ _ _ _ _ _ _ L D A W T) as (u&U&C&G).
 destruct (CsrPathIqRollExit.before_front _ _ _ _ _ _ _ _ _ _ L D A Br Pow F X U C G)
    as (j&h&E&Case&V).
 assert (Z:(j<=k)%nat) by lia. assert (O:younger j h k i) by (unfold younger;lia).
 pose proof (CsrPathIqRollExit.paid init env s q a b j h k L Z ltac:(lia) E Br X V) as J0.
 pose proof (WbRobRetained.prefix _ _ _ _ j L Z) as Lj.
 pose proof (CsrPathIqRollOrder.sampled _ _ _ _ _ _ _ _ _ Lj V Sa) as Wr.
 pose proof (CsrPathIqRollGap.quiet_front _ _ _ _ _ _ _ _ _ _ _ _ _ L D A W B Y T X Br J0 O E V) as Gap.
 pose proof (skipped_front _ _ _ _ _ _ _ _ _ L D A W T) as Run.
 exists t,(7-b)%nat. split;[exact Save|].
 pose proof (proj1 (proj1 (proj2 Br))) as Ib.
 replace (8-(7-b))%nat with (S b) by lia.
 apply (CsrPathIqPush.extend_front _ _ _ _ _ _ _ _ _ _ _ _ Lj E A I B Case V Sa ltac:(intros x K;apply Run;lia) Gap).
 destruct (Frame.at_edge _ _ _ _ Lj) as [f H]. pose proof (proj1 (RobSpan.spec _ _ H)) as Lim.
 pose proof (proj1 Sa) as Tp. pose proof (proj1 (proj1 Br)) as Tb. pose proof (proj2 E) as Eh.
 exact (IH t ltac:(lia) j h b Z E ltac:(lia) Wr).
Qed.
Theorem restore init env s k i p m r q :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i p m -> (i<=8)%nat -> 0<r<32 ->
 (forall t,(t<p)%nat -> forall j h b,(j<=k)%nat -> retired s j h -> (h<=8)%nat ->
   writer env s j h t b -> CsrPathIqVersion.linked env s j h r t b) ->
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=false -> flag (fst(s q)) 236994=true ->
 exists t l,CsrPathIqVersionRestore.saved env s q t l /\ CsrPathIqVersion.linked env s k i r t (8-l)%nat.
Proof. intros. eapply (restore_front init env s k i p m r q); eauto using arrived. Qed.
End CsrPathIqRecovery.
