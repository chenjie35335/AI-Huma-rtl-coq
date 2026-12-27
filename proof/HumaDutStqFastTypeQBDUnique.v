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

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue.

From Huma Require Import HumaDutStqFastTypeQBStdIssue.
From Huma Require Import HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBStdCause.
From Huma Require Import HumaDutStqFastTypeQBDRank HumaDutStqFastTypeQBDCompact
 HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite
 HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdCompact.
From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.
Module StqFastTypeQBDUnique.

Import StqFastTypeQBDHistory StqFastTypeQBStdCause StqFastTypeQBDRank.
Local Opaque StqFastTypeQBStdIssue.ports StqFastTypeQBStdWrite.ports StqFastTypeQBStdCompact.ports.
Lemma compact d st i k l : observed d st -> (i<16)%nat -> (k<8)%nat -> (l<8)%nat ->
 dispatched st i k -> dispatched st i l -> k=l.
Proof.
 intros H I K L A B. pose proof A as X. pose proof B as Y.
 destruct X as [p [P [M C]]]. destruct Y as [q [Q [W D]]].
 pose proof (StqFastTypeQBDExclusive.unique _ _ H _ _ _ I P Q M W) as E. subst q.
 pose proof (StqFastTypeQBDCompact.selected_index _ _ H _ _ K P C) as S.
 pose proof (StqFastTypeQBDCompact.selected_index _ _ H _ _ L P D) as T.
 unfold rank in S,T. destruct (Nat.lt_trichotomy k l) as [G | [G|G]];[|exact G|].
 - pose proof (RobEnqueue.ordered (req st) k l G (StqFastTypeQBDCompact.counted _ _ H k i ltac:(lia) A)). lia.
 - pose proof (RobEnqueue.ordered (req st) l k G (StqFastTypeQBDCompact.counted _ _ H l i ltac:(lia) B)). lia.
Qed.
Lemma update env s j i t k u l :
 wrote env s j i t k -> wrote env s j i u l -> t=u.
Proof.
 intros [[T [_ [V A]]] _] [[U [_ [W B]]] _].
 destruct (Nat.lt_trichotomy t u) as [G|[G|G]];[|exact G|].
 - rewrite (proj2 (A (S u) ltac:(lia))) in W. discriminate.
 - rewrite (proj2 (B (S t) ltac:(lia))) in V. discriminate.
Qed.
Theorem same start env s j p t k u l :
 DutTrace.legal start env s j -> StqDataIssue.supported p ->
 routed env s j p t k -> routed env s j p u l -> t=u /\ k=l.
Proof.
 intros L P [i [I [A X]]] [h [J [B Y]]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQBDOneHot.unique _ _ _ _ _ H (proj1 (StqFastTypeQBStdNormal.wires _ P)) I J A B) as E. subst h.
 pose proof (update _ _ _ _ _ _ _ _ X Y) as R. subst u.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(pose proof (proj1 (earlier _ _ _ _ _ _ X));lia))) as [e G].
 destruct X as [_ [K M]]. destruct Y as [_ [V N]].
 exact (conj eq_refl (compact _ _ _ _ _ G I K V M N)).
Qed.
End StqFastTypeQBDUnique.
