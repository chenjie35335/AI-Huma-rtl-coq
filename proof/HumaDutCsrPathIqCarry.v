From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStateNextStep.
From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutSpecCommit HumaDutStateNextCondition.
From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutSpecMap HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqVersionCurrent HumaDutCsrPathIqVersion HumaDutStateNextStep.
From Huma Require Import HumaDutCsrPathIqPredecessor.

Module CsrPathIqCarry.
Import CsrPathIqVersionWriter CsrPathIqVersionCurrent StqFastTypeQBOrder StateNextStep
 StateNextCondition CsrPathIqPredecessor CsrPathIqVersion.
Lemma includes b n : (b<n)%nat -> In b (newest n).
Proof. induction n;[lia|]. cbn [newest In]. intros. destruct (Nat.eq_dec b n);[auto|right;apply IHn;lia]. Qed.
Definition gap (s:nat->IFF) j h k i r :=
 forall v l,younger j h v l -> younger v l k i -> (l<8)%nat -> hit (fst(s v)) r l=false.
Section Transfer.
Variables (env:nat->State) (s:nat->IFF) (j h k i:nat) (r:Z).
Hypotheses (J:(0<j)%nat) (H:(h<8)%nat) (I:(i<=8)%nat)
 (Y:younger j h k i) (Run:running env k j) (G:gap s j h k i r).
Lemma latest p m: hit (fst(s j)) r h=true -> writer env s j h p m -> current env s k i r p m.
Proof.
 intros E W. unfold current,prefix. unfold younger in Y.
 destruct (Nat.eq_dec j k) as [->|M].
 - rewrite (final _ i h ltac:(lia) E);[exact W|intros;apply G;unfold younger;lia].
 - rewrite (none_before (hit (fst(s k)) r) i ltac:(intros;apply G;unfold younger;lia)).
   exists j,h. split;[lia|]. split.
   + intros v V. split;[apply Run;lia|]. unfold winner. apply none_before.
     intros l T. apply G;unfold younger;lia.
   + split;[apply Run;lia|]. split;[|exact W]. unfold winner. apply final;[exact H|exact E|].
     intros l T. apply G;unfold younger;lia.
Qed.
End Transfer.
Section Rest.
Variables (env:nat->State) (s:nat->IFF) (j h k i:nat) (r:Z).
Hypotheses (J:(0<j)%nat) (H:(h<8)%nat) (I:(i<=8)%nat)
 (Y:younger j h k i) (Run:running env k j) (G:gap s j h k i r).
Hypothesis Clear:hit (fst(s j)) r h=false.
Lemma idle : prefix (fst(s j)) h r=None ->
 prefix (fst(s k)) i r=None /\ SpecCommit.quiet env s r (Nat.pred j) (Nat.pred k).
Proof.
 intro N. unfold prefix in N. unfold younger in Y.
 assert (C:forall v l,(j<=v)%nat -> younger v l k i -> (l<8)%nat -> hit (fst(s v)) r l=false).
 { intros v l V K T. destruct (Nat.eq_dec v j) as [->|D];[|apply G;unfold younger in *;lia].
   destruct (Nat.lt_trichotomy l h) as [A|[->|A]];[|exact Clear|apply G;unfold younger in *;lia].
   apply (find_none _ _ N l). exact (includes _ _ A). }
 split.
 - unfold prefix. apply none_before. intros l L. apply C;unfold younger;lia.
 - intros v V. split;[apply Run;lia|]. unfold winner. apply none_before. intros;apply C;unfold younger;lia.
Qed.
Lemma pass p m : current env s j h r p m -> current env s k i r p m.
Proof.
 unfold current. destruct (prefix (fst(s j)) h r) as [l|] eqn:F.
 - intro W. pose proof (proj1 (find_some _ _ F)) as L. apply member in L.
   assert (G0:gap s j l k i r).
   { intros v z V K T. destruct (Nat.eq_dec v j) as [->|D];[|apply G;unfold younger in *;lia].
     destruct (Nat.lt_trichotomy z h) as [A|[->|A]];[|exact Clear|apply G;unfold younger in *;lia].
     apply (after _ _ _ F);unfold younger in V;lia. }
   unfold younger in Y.
   exact (latest env s j l k i r J ltac:(lia) I ltac:(unfold younger;lia) Run G0 p m (proj2 (find_some _ _ F)) W).
 - destruct (idle F) as [N Q]. rewrite N. intros (v&l&V&A&T).
   exists v,l. unfold younger in Y. split;[lia|]. split;[|exact T].
   intros x X. destruct (Nat.lt_ge_cases x j);[apply A|apply Q];lia.
Qed.
Lemma extend p m : linked env s j h r p m -> linked env s k i r p m.
Proof.
 intro L. induction L.
 - apply (bypass _ _ _ _ _ _ _ _ H0). now apply pass.
 - destruct (idle H1) as [N Q]. apply anchor;[exact H0|exact N|].
   destruct H2 as (v&F&V&A&T). exists v. unfold younger in Y. split;[exact F|]. split;[lia|]. split;[|exact T].
   intros x X. destruct (Nat.lt_ge_cases x j);[apply A|apply Q];lia.
 - eapply renamed;[exact H0|exact H1|exact H2|exact H3|exact H4|exact H5|now apply pass].
 - eapply repaired;[exact H0|exact H1|exact H2|exact H3|exact H4|exact H5|exact IHL].
Qed.
End Rest.
Lemma next env s k i r t b: SpecMap.hit (fst(s t)) r b=false ->
 linked env s k i r t b -> linked env s k i r t (S b).
Proof.
 intros F X.
 assert (P:prior (fst(s t)) (S b) r=prior (fst(s t)) b r) by (unfold prior;cbn [newest find];now rewrite F).
 destruct X.
 - exact (bypass _ _ _ _ _ _ _ _ (eq_trans P H) H0).
 - exact (anchor _ _ _ _ _ _ _ (eq_trans P H) H0 H1).
 - exact (renamed _ _ _ _ _ _ _ _ _ (eq_trans P H) H0 H1 H2 H3 H4 H5).
 - exact (repaired _ _ _ _ _ _ _ _ _ _ (eq_trans P H) H0 H1 H2 H3 H4 X).
Qed.
End CsrPathIqCarry.
