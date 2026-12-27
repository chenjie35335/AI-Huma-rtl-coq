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

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchPath HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqUpdate HumaDutStqDataForward.

From Huma Require Import HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqDataSelect HumaDutStqDataIssue
 HumaDutStqStaFields HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqFastMixed.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutStqDataVersion
 HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBStdControl.

From Huma Require Import HumaDutStqDataIssue HumaDutStqDataSelect HumaDutStqDataPrf.

From Huma Require Import HumaDutStqFastTypeQBDBound.

From Huma Require Import HumaDutStqFastTypeQBDClosed HumaDutStqDataSelect HumaDutStqDataPrf.
From Huma Require Import HumaDutStqFastTypeQBDTag HumaDutStqFastMixed HumaDutStqFastHistory
 HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataTag HumaDutStqDataVersion
 HumaDutStqFastTypeQBStdControl HumaDutStqDataFold HumaDutStqDataLive HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBDProducer.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDTag StqDataVersion.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma time prev j i x : (Nat.pred j<=fst (rs2 prev j i x)<=j)%nat.
Proof.
 unfold rs2. destruct (bitSlice x 20 25=?0);[cbn;lia|].
 induction i;cbn [version fst];[lia|]. destruct (StqDataFold.hit _ _ _);cbn;lia.
Qed.
Lemma active start env s j i a b k x :
 DutTrace.legal start env s j -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 span env s j i a b -> (a<=k /\ S k<j)%nat ->
 let v:=rs2 (fst(s j)) j i x in (k<fst v)%nat /\ StqFastHistory.active s k (fst v).
Proof.
 intros L E B M v. pose proof (time (fst(s j)) j i x) as I. fold v in I.
 split;[lia|]. intros n N.
 apply (WbRobCommit.running _ _ _ _ (MatchPath.earlier _ _ _ _ n L ltac:(lia))).
 destruct (Nat.eq_dec n j) as [->|J];[exact (proj1 (proj2 E))|].
 exact (proj1 (proj1 (proj2 (proj1 (proj1 B))) n ltac:(lia))).
Qed.
Theorem dispatched start env s j i a b k p :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StqFastTypeQBDClosed.prior_safe env s j i -> span env s j i a b ->
 last (std s j i) a j k p ->
 let st:=fst(s k) in StqDataPrf.tagno st (StqDataSelect.rf p)=tag s a b /\
 StqDataSelect.omit st p=(tag s a b=?0).
Proof.
 intros L N F Safe B W.
 pose proof (StqFastTypeQBDClosed.history _ _ _ _ L N F i Safe a b B) as G.
 destruct (StqFastTypeQBDBound.actual _ _ _ _ _ _ _ k p L N B G (proj1 W) (proj1 (proj2 W))) as (P&T&t&U&X).
 subst a. pose proof (proj1 W) as Q.
 destruct X as [r [R [A V]]]. pose proof V as [[M _] [K D]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (StqFastTypeQBDBound.issue _ _ _ _ H K D) as (Act&Y&[Z|Z]&_).
 2:{ exfalso;exact (N (S t) b ltac:(lia) Act Y Z). }
 exact (origin _ _ _ k p t b (MatchPath.earlier _ _ _ _ k L ltac:(lia)) P (ex_intro _ r (conj R (conj A V))) Z).
Qed.
Definition writes (s:nat->IFF) k a w t :=
 if StqDataForward.fast (fst(s k)) a then
  (forall c,In c live_producers -> StqDataMerge.hit (fst(s k)) a c=true ->
    StqFastHistory.winner s k t a c) /\ StqFastMixed.compatible s k a w
 else StqDataTag.stable s a k t.
Definition bound s j i a b x :=
 let v:=rs2 (fst(s j)) j i x in
 tag s a b=snd v /\
 forall k p,last (std s j i) a j k p -> snd v<>0 ->
 writes s k (snd v) (StqProtocol.bits (LoadHistory.key x)) (fst v).
Theorem producer start env s j i a b x :
 DutTrace.legal start env s j -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 StqFastTypeQBDClosed.prior_safe env s j i -> span env s j i a b -> bound s j i a b x ->
 StqFastTypeQBStdControl.producer env s j i a x.
Proof.
 intros L E N F Safe B [A G] k p W P T R.
 pose proof (active _ _ _ _ _ _ _ k x L E B (proj1 W)) as [Time Y].
 destruct (dispatched _ _ _ _ _ _ _ _ _ L N F Safe B W) as [D O].
 cbv zeta in A,G. unfold StqFastMixed.coherent. cbv zeta. rewrite D,O.
 destruct (tag s a b=?0) eqn:X;[exact (eq_trans (eq_sym A) (proj1 (Z.eqb_eq _ _) X))|]. rewrite A in X |- *. apply Z.eqb_neq in X.
 specialize (G k p W X). unfold writes in G.
 destruct (StqDataForward.fast _ _) eqn:V;try rewrite V in G.
 - destruct G as [C M]. exact (conj (conj eq_refl (conj X (conj Time (conj Y C)))) M).
 - exact (conj eq_refl (conj X G)).
Qed.
End StqFastTypeQBDProducer.
