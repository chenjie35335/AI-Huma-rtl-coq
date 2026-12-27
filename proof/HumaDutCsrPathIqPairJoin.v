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

From Huma Require Import HumaDutWbRobRetained HumaDutStqFastTypeQBOrder HumaDutCsrPathIqOrdered.
Import WbRobRetained StqFastTypeQBOrder CsrPathIqOrdered.

From Huma Require Import HumaDutStateNextWindow HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutStateNextPoolHistory HumaDutExDivTrace.
Import StateNextWindow.
From Huma Require Import HumaDutCsrPathIqPairSource HumaDutCsrPathIqPairCell
 HumaDutCsrPathIqPairHidden HumaDutCsrPathIqRingSlot HumaDutStateNextExclusive.
Module CsrPathIqPairJoin.
Import CsrPathIqPairSource.
Lemma ordered init env s j n m p l h u y c r v q :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 (y<=j)%nat -> hand env s j n p l h v -> hand env s u m y c r v ->
 address (fst(s p)) h=address (fst(s y)) r ->
 StateNextPoolHistory.last env s (address (fst(s p)) h) v p q ->
 StateNextPoolHistory.last env s (address (fst(s y)) r) v y q -> (y<=p)%nat.
Proof.
 intros L N P Y A B F H K. destruct (Nat.le_gt_cases y p);[assumption|].
 pose proof (CsrPathIqPairHidden.all init env s j n p l h v _ y L N P A F ltac:(lia)
   ltac:(intros x M;apply (proj2 (proj2 K));pose proof (proj1 H);lia)) as T.
 exfalso. exact (CsrPathIqRingSlot.visible _ _ _ eq_refl (proj1 (proj1 (proj2 (proj2 B)))) T).
Qed.
Lemma last init env s j n p l h v :
 DutTrace.legal init env s j -> hand env s j n p l h v ->
 exists q,StateNextPoolHistory.last env s (address (fst(s p)) h) v p q.
Proof.
 intros L [(t&d&Y&Sa&_) [_ [_ [_ [_ X]]]]]. pose proof (proj1 (proj1 Y)) as T. pose proof (proj1 Sa) as P.
 exact (StateNextPoolHistory.latest _ _ _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 P)
    ltac:(apply Z.mod_pos_bound;lia) (eq_sym X)).
Qed.
Lemma join init env s k j u n m p l h y c r v:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 (0<j<=u /\ u<k /\ y<=j)%nat -> ExDivTrace.rst env j=true -> ExDivTrace.rst env u=true ->
 recorded_tag (fst(s j)) n=v -> recorded_tag (fst(s u)) m=v -> v<>0 ->
 hand env s j n p l h v -> hand env s u m y c r v ->
 n=m /\ unallocated s j u n.
Proof.
 intros L N P J R Ru T T0 NZ A B.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj. pose proof (prefix _ _ _ _ u L ltac:(lia)) as Lu.
 destruct (last _ _ _ _ _ _ _ _ _ Lj A) as [q H]. destruct (last _ _ _ _ _ _ _ _ _ Lu B) as [x K].
 destruct (CsrPathIqPairCell.cell init env s k L N P j u n m p l h y c r v q x J R Ru T T0 NZ A B H K) as [<- F].
 pose proof A as [(t&d&Y&Sa&X&Sa0) [Hh [_ [Q _]]]]. pose proof (proj1 (proj1 Y)) as Time. pose proof (proj1 Sa) as Pos.
 pose proof B as [(t'&d'&Y'&Sa'&X'&Sa0') [Hr [_ [Q' _]]]]. pose proof (proj1 (proj1 Y')) as Time'.
 assert (p=y).
 { apply Nat.le_antisymm.
   - exact (ordered init env s u m n y c r j p l h v q Lu ltac:(intros a i Z;apply N;lia)
       ltac:(intros a Z;apply P;lia) ltac:(lia) B A (eq_sym F) K H).
   - exact (ordered init env s j n m p l h u y c r v q Lj ltac:(intros a i Z;apply N;lia)
       ltac:(intros a Z;apply P;lia) ltac:(lia) A B F H K). }
 subst y. assert (h=r).
 { unfold address in F. pose proof (Z.div_mod (head (fst(s p))+Z.of_nat h) 128 ltac:(lia)).
   pose proof (Z.div_mod (head (fst(s p))+Z.of_nat r) 128 ltac:(lia)). lia. }
 subst r. destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(lia))) as [g O].
 pose proof (StateNextExclusive.same_rank _ _ O _ _ _ Hh (proj1 (proj1 (proj2 X))) (proj1 (proj1 (proj2 X'))) Q Q') as Eq.
 subst c. assert (t=t').
 { destruct (Nat.lt_trichotomy t t') as [D|[D|D]];[|assumption|].
   - pose proof (sample _ _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ (S t') L ltac:(lia))
      (proj1 (proj2 X)) (proj1 (proj2 X')) ltac:(left;lia) Sa0 Sa0') as Z. unfold younger in Z;lia.
   - pose proof (sample _ _ _ _ _ _ _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
      (proj1 (proj2 X')) (proj1 (proj2 X)) ltac:(left;lia) Sa0' Sa0) as Z. unfold younger in Z;lia. }
 subst t'. assert (n=m) by (apply Nat2Z.inj;rewrite <-(proj2 (proj2 X));exact (proj2 (proj2 X'))).
 subst m. split;[reflexivity|]. intros z Z. apply (proj2 (proj2 (proj1 X')));lia.
Qed.
End CsrPathIqPairJoin.
