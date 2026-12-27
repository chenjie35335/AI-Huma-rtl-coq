From Stdlib Require Import ZArith Lia Bool.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutBus HumaDutMatchPath
 HumaDutPipelineDrobStaFlag HumaDutStqFastTypeQPlain HumaDutWbRobGeneration
 HumaDutNpcDeepStaTlbCompete HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbOwner
 HumaDutStqFastTypeQOpClass HumaDutLdOwnerOrigin.
Local Open Scope Z_scope.
Module PipelineDrobStaKind.
Import NpcDeepStaTlbCompete.
Lemma agree init env s j n a t l m :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 WbRobGeneration.origin env s j n a m -> (S a<t<j)%nat -> (l<3)%nat -> request (fst(s t)) l ->
 Bus.pick (fst(s t)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at l))=Z.of_nat n ->
 LdOwnerOrigin.kind_at (fst(s(S a))) m=6.
Proof.
 intros J N O U I V Id.
 destruct (PipelineDrobStaFlag.writer _ _ _ _ _ _ _ _ _ J N O U I V Id) as (_&[A [R _]]&_).
 pose proof (N (S a) m ltac:(lia) A R) as No.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S a) J ltac:(lia))) as [d H].
 rewrite (StqFastTypeQOpClass.request _ _ _ H A),orb_true_iff in R.
 destruct R as [K|R];[now apply Z.eqb_eq in K|].
 destruct (andb_prop _ _ R) as [K _]. apply Z.eqb_eq in K. contradiction.
Qed.
End PipelineDrobStaKind.
