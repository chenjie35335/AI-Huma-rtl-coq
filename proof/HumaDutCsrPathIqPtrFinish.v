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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagUnited HumaDutExDivTrace.

From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeFire
 HumaDutRobDoneTally HumaDutCsrPathFreeHead HumaDutRobDoneHistory.
From Huma Require Import HumaDutCsrPathFreeCursor HumaDutCsrPathIqRingEnd.
From Huma Require Import HumaDutCsrPathIqFillClosure HumaDutCsrPathIqFillVacated
 HumaDutCsrPathIqRollGap.
From Huma Require Import HumaDutCsrPathIqPtrUsed HumaDutCsrPathIqPtrPaid.
Import CsrPathFreeFire CsrPathIqOrdered CsrPathIqVersionWriter WbRobRetained StqFastTypeQBOrder
 CsrPathIqPtrUsed CsrPathIqFillVacated CsrPathIqPtrPaid.
From Huma Require Import HumaDutCsrPathIqPtrLast HumaDutCsrPathIqPtrBridge HumaDutCsrPathIqRingFire.
Import CsrPathIqPtrLast CsrPathIqPtrBridge CsrPathIqOrdered.
From Huma Require Import HumaDutCsrPathIqPtrRestore.
Import CsrPathIqPtrRestore.
Module CsrPathIqPtrFinish.
Lemma step init env s k i p m:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i p m -> prior env s k p m ->
 front (fst(s k)) i=stage (fst(s p)) m.
Proof.
 intros L N P A W IH. pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ L N P)) as D.
 destruct (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W) as [Pos Pow].
 pose proof (lane _ _ _ _ _ _ W) as I.
 destruct (latest _ _ _ p m (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) (proj1 Pos) ltac:(lia))
   as (q&b&Q&Y&[(B&X&T&H)|(->&T&Z&Safe&H)]);rewrite H.
 - destruct (CsrPathIqPtrPaid.earlier _ _ _ _ _ _ _ _ _ L D A W B Y X T)
     as (j&r&E&Case&Wr&Al). unfold clean in Case.
   assert (K:(j<=k)%nat) by lia.
   pose proof (WbRobRetained.prefix _ _ _ _ j L K) as Lj.
   pose proof (bound _ _ _ _ _ Lj E) as I0.
   pose proof (proj1 (CsrPathIqSampled.active _ _ _ _ _ _ _ Lj ltac:(intros z M;apply D;lia) E Wr)) as J.
   rewrite <- (advance _ _ _ _ (IH j r q b K E Wr Y) (eq_trans Al (eq_sym X))). symmetry.
   eapply gap;[exact L|exact D|exact A|exact W|exact Q|lia|lia|lia|intros x M;apply T;lia|].
   intros v l x c K' U0 E0 M. eapply (CsrPathIqOrdered.earlier init env s j r v l q b x c);
     [eapply WbRobRetained.prefix;[exact L|lia]|intros z T0;apply D;lia|unfold younger;lia|exact E|exact E0|exact Wr|exact M].
 - assert (Cases:(ExDivTrace.rst env q=false \/ flag (fst(s q)) 89879=true) \/
     (ExDivTrace.rst env q=true /\ flag (fst(s q)) 89879=false /\ flag (fst(s q)) 236994=true))
     by (unfold barrier in Z;tauto).
   destruct Cases as [R|(R&F&X)];[|exact (restored _ _ _ _ _ _ _ _ L D N P A W IH T Safe Q R F X)].
   pose proof (WbRobRetained.prefix _ _ _ _ (S q) L ltac:(lia)) as Lq.
   assert (Eq:front (fst(s(S q))) O=stage (fst(s(S q))) O).
   { unfold front,stage. rewrite (CsrPathFreeCursor.step _ _ _ _ Lq),(CsrPathFreeHead.step _ _ _ _ Lq).
     unfold CsrPathFreeHead.advance. destruct R as [R|R];rewrite R;reflexivity. }
   rewrite <- Eq. symmetry.
   eapply gap;[exact L|exact D|exact A|exact W|exact Q|lia|lia|lia|exact Safe|].
   intros v l x c K' U0 E M. left.
   destruct (Nat.lt_ge_cases q x);[lia|].
   pose proof (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) as Lv.
   assert (Dv:RobHistory.redirects env s v) by (intros z T0;apply D;lia).
   destruct R as [R|R].
   + apply Z.eqb_neq in R. exfalso. apply R. apply (proj2 (CsrPathIqSampled.active _ _ _ _ _ _ _ Lv Dv E M));lia.
   + rewrite (CsrPathIqRingEnd.no_flush _ _ _ _ _ _ _ Lv Dv E M q ltac:(lia)) in R;discriminate.
Qed.
Theorem aligned_writer init env s k i p m:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 retired s k i -> writer env s k i p m -> front (fst(s k)) i=stage (fst(s p)) m.
Proof.
 enough (A:forall n k i p m,(8*p+m<n)%nat -> DutTrace.legal init env s k ->
    StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
    retired s k i -> writer env s k i p m -> front (fst(s k)) i=stage (fst(s p)) m)
    by (apply (A (S (8*p+m)) k i p m);lia).
 induction n as [|n IH];intros z r t l B L N P E W;[lia|].
 apply (step _ _ _ _ _ _ _ L N P E W).
 intros j h y b K R X Y. pose proof (lane _ _ _ _ _ _ X).
 apply (IH j h y b);[unfold younger in Y;lia|exact (WbRobRetained.prefix _ _ _ _ _ L K)|
   intros a d C;apply N;lia|intros a C;apply P;lia|exact R|exact X].
Qed.
Theorem align init env s k : DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k -> aligned env s k.
Proof.
 intros L N P u h p a U I R E C.
 pose proof (WbRobRetained.prefix _ _ _ _ u L ltac:(lia)) as Lu.
 destruct (CsrPathIqOnceRank.granted _ _ _ _ _ _ _ Lu (proj1 U) I E C) as (J&_&m&b&_&_&W&_).
 destruct (CsrPathIqRingFire.consumed _ _ _ _ _ _ _ _ Lu C W) as (_&r&_&X&_&T).
 destruct (fresh _ _ _ _ _ Lu (proj1 U) I E) as (y&c&Y&Z).
 destruct (CsrPathIqRollGap.unique _ _ _ _ _ _ _ _ _ Lu Y W) as [-> ->].
 cbn [RobTally.tally] in T. rewrite Z in T. cbn [Z.b2z] in T.
 transitivity (stage (fst(s p)) m). exact (aligned_writer _ _ _ _ _ _ _ Lu ltac:(intros v d K;apply N;lia) ltac:(intros v K;apply P;lia) J W).
 unfold stage. replace (RobTally.tally (used (fst(s p))) m) with (Z.of_nat r) by lia. exact X.
Qed.
Theorem once init env s k : DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k -> CsrPathIqOncePool.retired env s k.
Proof.
 intros L N P. apply (CsrPathIqFillClosure.once _ _ _ _ L N P).
 intros u h p a U I R E C q Q T F. exact (align _ _ _ _ L N P u h p a U I R E C).
Qed.
End CsrPathIqPtrFinish.
