From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutPack HumaDutExLoadMaskCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobDoneHead
 HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneSpan HumaDutResetOffers HumaDutMatchDecodeBus
 HumaDutStateNextSource HumaDutWbRobEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextOnce.
From Huma Require Import HumaDutStateNextHold HumaDutStateNextClaim.
Module StateNextUnique.
Import StateNextOnce WbRobRetained RobTally StateNextSource RobEnqueue StateNextClaim.
Lemma held start env s j i : DutTrace.legal start env s (S j) ->
 (i<8)%nat -> MatchDecodeBus.take_rename (fst (s j))=false ->
 (offer (fst (s j)) i=false \/ take (fst (s j)) i=true) ->
 offer (fst (s (S j))) i=false.
Proof.
 intros L I X B. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 rewrite (capture _ _ _ H U _ I).
 destruct (links i I) as [P [Q E]].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (DutInput.at_edge _ _ _ _ K) as [f [G [A _]]].
 destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
 exact (StateNextHold.clear _ _ _ _ b G I P Q E (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)) X B).
Qed.
Lemma consumed start env s p i t u : DutTrace.legal start env s (S u) ->
 (p<=t<u)%nat -> selected env s i u p -> active (fst (s (S t))) i ->
 ~ active (fst (s (S u))) i.
Proof.
 intros L B [_ [_ [_ [_ Stall]]]] [I A] [_ Y].
 assert (N:forall v,(t<v<=u)%nat -> offer (fst (s (S v))) i=false).
 { induction v as [|v IH];intros V;[lia|].
   apply (held _ _ _ _ i (WbRobRetained.prefix _ _ _ _ (S (S v)) L ltac:(lia)) I (proj2 (Stall (S v) ltac:(lia)))).
   destruct (Nat.eq_dec t v) as [->|D];[now right|left;apply IH;lia]. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (proj1 (RobOffers.eligible _ _ H i I Y))) as X.
 rewrite (N u ltac:(lia)) in X. discriminate.
Qed.
Theorem unique start env s k m n a t i p q b u :
 DutTrace.legal start env s k -> (m<=k)%nat ->
 trace env s k n a t i p -> trace env s m q b u i p -> t=u /\ n=q.
Proof.
 intros L M [T [_ [[A H] X]]] [U [_ [[B G] Y]]].
 assert (D:t=u).
 { destruct (Nat.lt_trichotomy t u) as [V|[V|V]];[|exact V|].
   - exfalso. exact (consumed _ _ _ p i t u (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia))
       ltac:(pose proof (proj1 (proj1 X));lia) (proj1 Y) A B).
   - exfalso. exact (consumed _ _ _ p i u t (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))
       ltac:(pose proof (proj1 (proj1 Y));lia) (proj1 X) B A). }
 subst u. split;[reflexivity|lia].
Qed.
End StateNextUnique.
