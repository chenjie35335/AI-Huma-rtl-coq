From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.
From Huma Require Import HumaDutStateNextStep.
From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutStateNextCondition.
From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutSpecMap HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionCurrent HumaDutCsrPathIqVersion
 HumaDutSpecAnchor HumaDutSpecTimeline HumaDutStateNextStep.
From Huma Require Import HumaDutCsrPathIqPredecessor HumaDutCsrPathMarkerOrigin.
From Huma Require Import HumaDutCsrPathIqPrefix HumaDutCsrPathIqVersionRestore.
From Huma Require Import HumaDutCsrPathIqPrepaid HumaDutCsrPathIqRecovery HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited.
Module CsrPathIqDependency.
Import CsrPathIqOrdered CsrPathIqVersionWriter CsrPathIqSampled CsrPathIqVersionCurrent
 StqFastTypeQBOrder StateNextStep StateNextCondition CsrPathIqPredecessor CsrPathIqPrefix.
Lemma includes b n : (b<n)%nat -> In b (newest n).
Proof. induction n;[lia|]. cbn [newest In]. intros. destruct (Nat.eq_dec b n);[auto|right;apply IHn;lia]. Qed.
Lemma found init env s r k:
 DutTrace.legal init env s k ->
 exists q, SpecAnchor.final_event env s r k q /\ SpecTimeline.event env s r q<>None.
Proof.
 induction k as [|k IH];intro L.
 - exists O. split;[split;[lia|intros;lia]|].
   unfold SpecTimeline.event. rewrite (SpecTimeline.at_zero _ _ _ L);discriminate.
 - destruct (SpecTimeline.event env s r (S k)) eqn:E.
   + exists (S k). split;[split;[lia|intros;lia]|congruence].
   + destruct (IH (DutEdge.previous _ _ _ _ L)) as [q [[Q F] X]].
     exists q. split;[|exact X]. split;[lia|]. intros u U.
     destruct (Nat.eq_dec u (S k)) as [->|];[exact E|apply F;lia].
Qed.
Definition obligation env (s:nat->IFF) k i r p m :=
 match prior (fst(s p)) m r with
 | Some b=>paid env s k i r p b
 | None=>forall q,SpecAnchor.final_event env s r (Nat.pred p) q ->
    let st:=fst(s q) in
    flag st PhysicalGuard.running=true -> flag st 89879=false ->
    if flag st 236994 then exists t h,CsrPathIqVersionRestore.saved env s q t h /\
       CsrPathIqVersion.linked env s k i r t (8-h)%nat
    else forall b,SpecMap.grant st r=Some b -> paid env s k i r q b
 end.
Section Use.
Variables init:State.
Variables (env:nat->State) (s:nat->IFF) (k i p m:nat) (r:Z).
Hypotheses (L:DutTrace.legal init env s k) (D:RobHistory.redirects env s k)
 (A:frontier s k i) (W:writer env s k i p m) (I:(i<=8)%nat) (B:0<r<32).
Lemma anchor_front q :
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 (flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=true) ->
 CsrPathIqVersion.linked env s k i r p m.
Proof.
 intros Y T F.
 pose proof (proj1 (CsrPathIqSampled.active_front _ _ _ _ _ _ _ L D A W)) as P. pose proof (proj1 T) as Q.
 assert (No:forall j l,(q<j)%nat -> younger j l k i -> (l<8)%nat -> hit (fst(s j)) r l=false).
 { intros j l J O U. destruct (hit (fst(s j)) r l) eqn:E;[exfalso|reflexivity].
   assert (K:(j<=k)%nat) by (unfold younger in O;lia).
   pose proof (WbRobRetained.prefix _ _ _ _ _ L K) as H.
   destruct (witness _ _ _ _ _ _ H ltac:(lia) U B E) as (x&b&[C [_ [_ V]]]&S0).
   pose proof (earlier_front _ _ _ _ _ _ _ _ _ _ _ L D O C A V W) as M.
   assert (N:(q<x)%nat).
   { destruct (Nat.lt_ge_cases q x);[lia|].
     destruct (held _ _ _ _ _ _ _ H ltac:(intros a Z;apply D;lia) C V q ltac:(lia)) as [R G].
     specialize (F R). congruence. }
   pose proof V as (a&d&[_ [[G _] _]]&_).
   unfold younger in M. destruct (Nat.eq_dec x p) as [->|N0].
   - unfold prior in Y. pose proof (find_none _ _ Y b) as U0.
     specialize (U0 (includes b m ltac:(lia))). congruence.
   - rewrite (absent _ _ _ _ _ x b T ltac:(lia) G) in S0. discriminate. }
 apply CsrPathIqVersion.anchor;[exact Y| |].
 - apply none_before. intros h H. apply No;unfold younger;lia.
 - exists q. split;[exact T|]. split;[lia|]. split;[|exact F].
   intros j J. split;[exact (skipped_front _ _ _ _ _ _ _ _ _ L D A W T j ltac:(lia))|].
   apply none_before. intros h H. apply No;unfold younger;lia.
Qed.
Theorem linked_front : obligation env s k i r p m -> CsrPathIqVersion.linked env s k i r p m.
Proof.
 intro G. pose proof (CsrPathIqSampled.active_front _ _ _ _ _ _ _ L D A W) as [P V].
 unfold obligation in G. destruct (prior (fst(s p)) m r) as [b|] eqn:Y.
 - refine (CsrPathIqVersion.bypass _ _ _ _ _ p m b Y _).
   refine (latest_front _ _ _ _ _ _ _ _ _ _ L D A W I B _ V G).
   intros x l Z U T. unfold younger in U,T. assert (x=p) by lia. subst x.
   exact (after _ _ _ Y l ltac:(lia)).
 - destruct (found init env s r (Nat.pred p) (WbRobRetained.prefix _ _ _ _ (Nat.pred p) L ltac:(lia))) as [q [T E]].
   specialize (G q T). cbv zeta in G.
   destruct (flag (fst(s q)) PhysicalGuard.running) eqn:R.
   2:{ exact (anchor_front _ Y T ltac:(congruence)). }
   destruct (flag (fst(s q)) 89879) eqn:F.
   { exact (anchor_front _ Y T ltac:(congruence)). }
   specialize (G eq_refl eq_refl).
   destruct (flag (fst(s q)) 236994) eqn:M.
   + destruct G as [t [h [Q H]]]. exact (CsrPathIqVersion.repaired _ _ _ _ _ p m q t h Y T R F M Q H).
   + destruct (SpecMap.grant (fst(s q)) r) as [b|] eqn:Z.
     2:{ unfold SpecTimeline.event in E. rewrite R,F,M,Z in E. contradiction. }
     refine (CsrPathIqVersion.renamed _ _ _ _ _ p m q b Y T R F M Z _).
     refine (latest_front _ _ _ _ _ _ _ _ _ _ L D A W I B _ _ (G b eq_refl)).
     * intros x l H U K. unfold younger in U,K.
       destruct (Nat.eq_dec x p) as [->|N].
       { exact (find_none _ _ Y l (includes l m ltac:(lia))). }
       destruct (Nat.eq_dec x q) as [->|N0].
       { exact (after _ _ _ Z l ltac:(lia)). }
       exact (absent _ _ _ _ _ x l T ltac:(lia) H).
     * intros x X. destruct (Nat.eq_dec x q) as [->|N].
       { apply Z.eqb_eq. exact (CsrPathMarkerOrigin.powered _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) R). }
       exact (skipped_front _ _ _ _ _ _ _ _ _ L D A W T x ltac:(lia)).
Qed.
End Use.
Section Use.
Variables init:State.
Variables (env:nat->State) (s:nat->IFF) (k i p m:nat) (r:Z).
Hypotheses (L:DutTrace.legal init env s k) (D:RobHistory.redirects env s k)
 (A:retired s k i) (W:writer env s k i p m) (I:(i<=8)%nat) (B:0<r<32).
Lemma anchor q :
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 (flag (fst(s q)) PhysicalGuard.running=true -> flag (fst(s q)) 89879=true) ->
 CsrPathIqVersion.linked env s k i r p m.
Proof. exact (anchor_front init env s k i p m r L D (arrived _ _ _ A) W I B q). Qed.
Theorem linked : obligation env s k i r p m -> CsrPathIqVersion.linked env s k i r p m.
Proof. exact (linked_front init env s k i p m r L D (arrived _ _ _ A) W I B). Qed.
End Use.
Definition recovery env (s:nat->IFF) k i r p m :=
 prior (fst(s p)) m r=None ->
 forall q,SpecAnchor.final_event env s r (Nat.pred p) q ->
    let st:=fst(s q) in
    flag st PhysicalGuard.running=true -> flag st 89879=false -> flag st 236994=true ->
    exists t h,CsrPathIqVersionRestore.saved env s q t h /\
       CsrPathIqVersion.linked env s k i r t (8-h)%nat.
Lemma bound b n : In b (newest n) -> (b<n)%nat.
Proof. induction n;cbn [newest In];[tauto|]. intros [<-|X];[lia|specialize (IHn X);lia]. Qed.
Lemma settled_front init env s k i p m r :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 writer env s k i p m -> 0<r<32 -> recovery env s k i r p m ->
 obligation env s k i r p m.
Proof.
 intros L D A W B G. pose proof (proj1 (CsrPathIqSampled.active_front _ _ _ _ _ _ _ L D A W)) as P.
 unfold obligation. destruct (prior (fst(s p)) m r) as [b|] eqn:Y.
 - unfold prior in Y. apply find_some in Y as [M X]. apply bound in M.
   assert (I:(m<8)%nat) by (destruct W as (t&d&T&_);exact (proj1 (proj1 (proj2 T)))).
   exact (CsrPathIqPrepaid.earlier_front init env s k i p m r p b L D A W B ltac:(lia)
       ltac:(unfold younger;lia) X ltac:(intros u U;lia)).
 - intros q T. cbv zeta. intros R F. destruct (flag (fst(s q)) 236994) eqn:K.
   + exact (G Y q T R F K).
   + intros b Z. unfold SpecMap.grant in Z. apply find_some in Z as [M X]. apply bound in M.
     destruct T as [V U].
     apply (CsrPathIqPrepaid.earlier_front init env s k i p m r q b L D A W B M ltac:(unfold younger;lia) X).
     intros x Q. pose proof (WbRobRetained.prefix _ _ _ _ x L ltac:(lia)) as H.
     destruct (Nat.eq_dec x q) as [->|N].
     * exact (conj (CsrPathMarkerOrigin.powered _ _ _ _ H R) (conj F K)).
     * specialize (U x ltac:(lia)). unfold SpecTimeline.event in U.
       destruct (flag _ PhysicalGuard.running) eqn:C;[|discriminate].
       destruct (flag _ 89879) eqn:J;[discriminate|].
       destruct (flag _ 236994) eqn:E;[discriminate|].
       exact (conj (CsrPathMarkerOrigin.powered _ _ _ _ H C) (conj J E)).
Qed.
Lemma settled init env s k i p m r :
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> 0<r<32 -> recovery env s k i r p m ->
 obligation env s k i r p m.
Proof. intros. eapply (settled_front init env s k i p m r); eauto using arrived. Qed.
Theorem automatic_front init env s k i r p m :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 frontier s k i -> writer env s k i p m ->
 (i<=8)%nat -> 0<r<32 -> CsrPathIqVersion.linked env s k i r p m.
Proof.
 revert k i m. induction p as [p IH] using lt_wf_ind. intros k i m L N P A W I B.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 apply (linked_front _ _ _ _ _ _ _ _ L D A W I B).
 apply (settled_front _ _ _ _ _ _ _ _ L D A W B).
 intros Y q T. cbv zeta. intros R F X.
 refine (CsrPathIqRecovery.restore_front _ _ _ _ _ _ _ _ _ L D N P A W I B _ Y T R F X).
 intros t U j h b K E J M.
 exact (IH t U j h b (WbRobRetained.prefix _ _ _ _ j L K)
   ltac:(intros a l V;apply N;lia) ltac:(intros a V;apply P;lia) (arrived _ _ _ E) M J B).
Qed.
Theorem automatic init env s k i r p m :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i p m ->
 (i<=8)%nat -> 0<r<32 -> CsrPathIqVersion.linked env s k i r p m.
Proof. intros. eapply (automatic_front init env s k i r p m); eauto using arrived. Qed.
Definition source env s k i r p m :=
 CsrPathIqVersion.linked env s k i r p m \/
 (RobHistory.redirects env s k /\ recovery env s k i r p m) \/
 (StqFastTypeQPlain.no_atomic s k /\ StqFastTypeQBUnited.pending env s k).
Theorem resolve init env s k i r p m :
 DutTrace.legal init env s k -> retired s k i -> writer env s k i p m ->
 (i<=8)%nat -> 0<r<32 -> source env s k i r p m ->
 CsrPathIqVersion.linked env s k i r p m.
Proof.
 intros L A W I B [Y|[[D G]|[N P]]];[exact Y| |].
 - exact (linked _ _ _ _ _ _ _ _ L D A W I B (settled _ _ _ _ _ _ _ _ L D A W B G)).
 - exact (automatic _ _ _ _ _ _ _ _ L N P A W I B).
Qed.
End CsrPathIqDependency.
