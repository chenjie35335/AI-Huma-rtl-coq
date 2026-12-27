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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutRobDoneSpan.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBLaneOrder
 HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutSpecMap.

From Huma Require Import HumaDutCsrPathIqPredecessor HumaDutStqFastTypeQBNoKill
 HumaDutStqFastTypeQBLaneOrder.
From Huma Require Import HumaDutCsrPathIqPrefix.
From Huma Require Import HumaDutCsrPathIqRetired HumaDutCsrPathIqFault HumaDutCsrPathIqPaid
 HumaDutCsrPathIqHit HumaDutCsrPathIqArrive HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBLaneOrder.
Module CsrPathIqPrepaid.
Import CsrPathIqOrdered CsrPathIqVersionWriter StqFastTypeQBOrder CsrPathIqPredecessor
 CsrPathIqPrefix.
Theorem earlier_front init env s k i p m r q b :
 DutTrace.legal init env s k ->
 RobHistory.redirects env s k -> frontier s k i -> writer env s k i p m -> 0<r<32 ->
 (b<8)%nat -> younger q b p m -> SpecMap.hit (fst(s q)) r b=true ->
 StqFastTypeQBNoKill.safe env s q p -> paid env s k i r q b.
Proof.
 intros L D A W B I Y X T.
 destruct (source_generation_front _ _ _ _ _ _ _ L D A W) as (t&d&G&P).
 pose proof (proj1 (proj1 G)) as U. pose proof (proj1 (proj2 G)) as V.
 pose proof P as (Z&H&J&_&F&_).
 pose proof Y as Y0. unfold younger in Y0.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 assert (S0:StqFastTypeQBNoKill.safe env s q (S t)).
 { intros x K. destruct (Nat.lt_ge_cases x p);[apply T;lia|]. split.
   - destruct (Nat.eq_dec x p) as [->|];[exact H|exact (proj1 (F x ltac:(lia)))].
   - exact (CsrPathIqPrefix.before init env s p t m Lt (proj1 V)
       (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ Lt V)
       ltac:(lia) ltac:(intros;apply F;lia) x ltac:(lia)). }
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))) as [f O].
 pose proof (proj1 (CsrPathIqHit.launch _ _ _ _ O I X)) as S1.
 destruct (CsrPathIqArrive.before _ _ _ _ _ _ _ _ _ Lt V P I Y S1 S0) as (a&e&Q&Act&Sa&Y1).
 destruct (CsrPathIqRetired.before_front init env s k i a b (S t) m L A G Y1 Act
    ltac:(intros x M;apply S0;lia)) as (j&h&E&C&Br).
 assert (K:(j<=k)%nat) by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ j L K) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [w Wj].
 assert (U0:flag (fst(s j)) 89879=false \/ (S h<RobSpan.count (fst(s j)))%nat).
 { destruct C as [[_ Nil]|[-> M]];[left;exact Nil|right;destruct A;lia]. }
 destruct (CsrPathIqFault.clean _ _ Wj h (proj2 E) U0) as [IRQ No].
 exists j,h. split;[unfold younger;lia|].
 exact (CsrPathIqPaid.writer _ _ _ _ _ _ _ _ _ _ Lj E B Br Sa X IRQ No).
Qed.
Theorem earlier init env s k i p m r q b :
 DutTrace.legal init env s k ->
 RobHistory.redirects env s k -> retired s k i -> writer env s k i p m -> 0<r<32 ->
 (b<8)%nat -> younger q b p m -> SpecMap.hit (fst(s q)) r b=true ->
 StqFastTypeQBNoKill.safe env s q p -> paid env s k i r q b.
Proof. intros. eapply (earlier_front init env s k i p m r q b); eauto using arrived. Qed.
End CsrPathIqPrepaid.
