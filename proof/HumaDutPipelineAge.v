From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutDecl HumaDutGuard.
From Huma Require Import HumaDutFrame HumaDutEdge HumaDutLoadCore HumaDutBus HumaDutGprIqLayout
 HumaDutWbRobNonzero HumaDutWbRobRetained HumaDutGprOpIq HumaDutGprIqDispatch
 HumaDutCsrPathRowLaunch HumaDutCsrPathRowIssue HumaDutRobDonePhysical HumaDutRobDonePort
 HumaDutGprIqHistory HumaDutPrf HumaDutWbRobTransition.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStqFastTypeQBHeldSerial HumaDutStqFastTypeQBHeldOneIssue
 HumaDutStqFastTypeQBHeldRelay HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeShort HumaDutNpcDeepLifeBudget
 HumaDutRobDoneEnqueue HumaDutCsrPathRowHistory HumaDutRobDonePort.
From Huma Require Import HumaDutPipelineRetired HumaDutStqWrite.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStqFastTypeQBHeldLong.
From Huma Require Import HumaDutPipelineHold HumaDutStqFastTypeQBHeldSpan.
Module PipelineAge.
Import Bus LoadLogic WbRobRetained CsrPathRowIssue CsrPathRowLaunch StqFastTypeQBHeldOneIssue.
Definition safe (s:nat->IFF) j k l :=
 forall t m, CsrPathRowIssue.route s t m k l -> RobEnqueue.active (fst(s(S t))) m ->
 NpcDeepLifeShort.short s (S t) (Nat.pred j) \/
 NpcDeepLifeBudget.bounded s (S t) (Nat.pred j) (RobEnqueue.rank (fst(s(S t))) m).
Theorem issued init env s j k n l :
 DutTrace.legal init env s j -> (0<k<=j)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 (forall q,(k<=q<Nat.pred j)%nat -> NpcDeepLifeWindow.running env s q) ->
 safe s j k l -> emission s j n k l.
Proof.
 intros L K N B E X U G.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ (prefix _ _ _ _ k L (proj2 K)) (proj1 K) B E)
  as (t&m&Path&_&A&Y&R).
 specialize (G t m Path A).
 destruct Path as (i&W&_). pose proof (proj1 (proj1 W)) as T.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (RobEnqueue.position _ _ H _ A) as [Rank P].
 assert (Run:forall q,(S t<=q<Nat.pred j)%nat -> NpcDeepLifeWindow.running env s q).
 { intros q Q. destruct (Nat.lt_ge_cases q k);[|apply U;lia].
   destruct (R q ltac:(lia)) as [V [F _]]. exact (conj V F). }
 assert (Z:S(Nat.pred j)=j) by lia.
 pose proof (prefix _ _ _ _ (Nat.pred j) L ltac:(lia)) as M.
 assert (Bound:NpcDeepLifeBudget.bounded s (S t) (Nat.pred j) (RobEnqueue.rank (fst(s(S t))) m)).
 { destruct G as [G|G];[exact (NpcDeepLifeShort.below _ _ _ _ _ _ M Run Rank G)|exact G]. }
 apply (StqFastTypeQBHeldSerial.current _ _ _ _ _ _ _ _ _ L K B W E X).
 pose proof (NpcDeepLifeBudget.protect init env s (S t) (Nat.pred j) n _
    ltac:(rewrite Z;exact L) N (eq_trans (eq_sym P) (eq_trans (eq_sym Y) X)) Run Bound) as A0.
 rewrite Z in A0. exact A0.
Qed.
Theorem fresh init env s k n l :
 DutTrace.legal init env s k -> (0<k)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 safe s k k l -> CsrPathRowIssue.fresh s k l.
Proof.
 intros L K N B E X G.
 destruct (issued init env s k k n l L ltac:(lia) N B E X ltac:(intros;lia) G)
 as (_&_&_&_&F&_). exact F.
Qed.
Definition safe_until (s:nat->IFF) j k l :=
 safe s j k l /\ forall q,(k<=q<Nat.pred j)%nat -> flag (fst(s q)) 89879=false.
Theorem start_of init env s j n l k :
 DutTrace.legal init env s j -> (l<6)%nat ->
 StqFastTypeQBHeldLong.start s j n l k -> safe_until s j k l ->
 CsrPathRowIssue.fresh s k l /\ unallocated s k j n.
Proof.
 intros L B (K&E&T&R) [G D].
 pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg l))) as W.
 change (0<=tag (fst(s k)) l<128) in W.
 assert (Run:forall q,(k<=q<Nat.pred j)%nat -> NpcDeepLifeWindow.running env s q).
 { intros q Q. split;[|apply D;lia].
   exact (PipelineRetired.power init env s q (prefix _ _ _ _ q L ltac:(lia)) (R q ltac:(lia))). }
 destruct (issued init env s j k n l L ltac:(lia) ltac:(lia) B E T Run G)
   as (_&_&_&_&F&U). exact (conj F U).
Qed.

Definition covers (s:nat->IFF) j n l :=
 StqFastTypeQBHeldRelay.recent s j n l \/ forall k, StqFastTypeQBHeldRelay.prior s j n l k ->
 safe s j k l.
Theorem recent_of init env s j n l :
 DutTrace.legal init env s j -> (l<6)%nat -> covers s j n l -> StqFastTypeQBHeldRelay.recent s j n l.
Proof.
 intros L B [X|X];[exact X|]. intros k P. specialize (X k P). pose proof (PipelineHold.interval _ _ _ _ _ _ _ L B P) as U.
 destruct P as (K&E&T&_&_&R).
 refine (start_of init env s j n l k L B (conj K (conj E (conj T R))) (conj X _)).
 intros q Q. destruct (Nat.eq_dec q k) as [->|H];[|apply U;lia].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))) as [d H].
 exact (proj1 (StqFastTypeQBHeldSpan.ordinary _ _ _ H B E)).
Qed.
Definition valid s j n l :=
 StqFastTypeQBHeldLong.valid s j n l \/
 forall k, StqFastTypeQBHeldLong.start s j n l k -> safe_until s j k l.
Theorem long init env s j n l :
 DutTrace.legal init env s j -> (l<6)%nat -> valid s j n l -> StqFastTypeQBHeldLong.valid s j n l.
Proof.
 intros L B [X|X];[exact X|]. intros k P.
 exact (start_of init env s j n l k L B P (X k P)).
Qed.
End PipelineAge.
