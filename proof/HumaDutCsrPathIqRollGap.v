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

From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutStateNextCondition.
From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth
 HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionCurrent HumaDutSpecAnchor.

From Huma Require Import HumaDutCsrPathIqPrefix.
From Huma Require Import HumaDutCsrPathIqCarry HumaDutCsrPathIqRollOrder HumaDutStqFastTypeQBBirth.
Module CsrPathIqRollGap.
Import CsrPathIqOrdered CsrPathIqVersionWriter CsrPathIqSampled CsrPathIqVersionCurrent
 StqFastTypeQBOrder StateNextCondition CsrPathIqPrefix StqFastTypeQBBirth.
Lemma unique init env s j h t b u c :
 DutTrace.legal init env s j -> writer env s j h t b -> writer env s j h u c -> t=u /\ b=c.
Proof.
 intros L (a&r&W&A&_&T&_&P&_) (v&d&Y&B&_&U&_&Q&_).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L W Y) as [-> ->]. split;[|reflexivity].
 destruct (Nat.lt_trichotomy t u) as [X|[X|X]];[|assumption|].
 - rewrite (proj2 (P u ltac:(lia))) in U. discriminate.
 - rewrite (proj2 (Q t ltac:(lia))) in T. discriminate.
Qed.
Lemma quiet_front init env s k i r p m q a b j h:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> frontier s k i ->
 writer env s k i p m -> 0<r<32 ->
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 flag (fst(s q)) 236994=true ->
 branch env s q (slot (fst(s q))) a b -> (q<j)%nat -> younger j h k i -> retired s j h ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 CsrPathIqCarry.gap s j h k i r.
Proof.
 intros L D A W B Y T R X J Q E G v l V Z I.
 destruct (hit (fst(s v)) r l) eqn:H;[exfalso|reflexivity].
 assert (K:(0<v<=k)%nat) by (unfold younger in *;lia).
 pose proof (WbRobRetained.prefix _ _ _ _ v L (proj2 K)) as Lv.
 destruct (witness _ _ _ _ _ _ Lv (proj1 K) I B H) as (x&c&[F [_ [_ M]]]&N).
 pose proof (CsrPathIqRollOrder.after _ _ _ _ _ _ _ _ _ _ _ _ Lv ltac:(intros z P;apply D;lia) J V E F R X G M) as U.
 pose proof (earlier_front _ _ _ _ _ _ _ _ _ _ _ L D Z F A M W) as Q0.
 pose proof M as (f&d&[_ [[I0 _] _]]&_). unfold younger in Q0.
 destruct (Nat.eq_dec x p) as [->|T0].
 - rewrite (find_none _ _ Y c (CsrPathIqCarry.includes c m ltac:(lia))) in N. discriminate.
 - rewrite (absent _ _ _ _ _ x c T ltac:(lia) I0) in N. discriminate.
Qed.
Lemma quiet init env s k i r p m q a b j h:
 DutTrace.legal init env s k -> RobHistory.redirects env s k -> retired s k i ->
 writer env s k i p m -> 0<r<32 ->
 prior (fst(s p)) m r=None -> SpecAnchor.final_event env s r (Nat.pred p) q ->
 flag (fst(s q)) 236994=true ->
 branch env s q (slot (fst(s q))) a b -> (q<j)%nat -> younger j h k i -> retired s j h ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 CsrPathIqCarry.gap s j h k i r.
Proof. intros. eapply (quiet_front init env s k i r p m q a b j h); eauto using arrived. Qed.
End CsrPathIqRollGap.
