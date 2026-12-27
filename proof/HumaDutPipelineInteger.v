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
From Huma Require Import HumaDutPipelineAge HumaDutPipelineJoint.
Module PipelineInteger.
Import Bus LoadLogic WbRobRetained WbRobNonzero GprOpIq GprIqLayout CsrPathRowIssue CsrPathRowLaunch.
Definition current s j l := fresh s j l \/ PipelineAge.safe s j j l \/ PipelineJoint.live s j.
Lemma resolve init env s j n l :
 DutTrace.legal init env s j -> (0<j)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s j)) (emit l)=true -> tag (fst(s j)) l=Z.of_nat n ->
 current s j l -> fresh s j l.
Proof.
 intros L J N B E X [F|[Q|Q]];[exact F| |].
 - exact (PipelineAge.fresh _ _ _ _ _ _ L J N B E X Q).
 - exact (PipelineJoint.fresh _ _ _ _ _ _ L Q J N B E X).
Qed.
Definition request (n:nat) : packet_condition := fun s t _ j k =>
 (S(S t)<=j)%nat /\ forall l,(l<6)%nat -> k=arg l ->
 tag (fst(s j)) l=Z.of_nat n /\ current s j l.
Section Slot.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k n t m:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:(n<128)%nat.
Hypothesis A:allocated_lane s k n t m.
Lemma selected j l : (j<k)%nat -> (l<6)%nat ->
 flag (fst(s j)) (emit l)=true -> request n s t m j (arg l) ->
 GprIqDispatch.route s t m j (arg l).
Proof.
 intros J B V [T H]. destruct (H l B eq_refl) as [X G].
 pose proof (resolve init env s j n l (prefix _ _ _ _ j L ltac:(lia)) ltac:(lia) N B V X G) as F.
 destruct (identify _ _ _ k j n l L ltac:(lia) N B V X F
   (fun q Q=>proj2 (proj2 (proj1 A)) q ltac:(lia))) as (u&h&O&i&[W [Y D]]&P).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L O A) as [-> ->].
 exists i,l. exact (conj W (conj B (conj eq_refl (conj P D)))).
Qed.
Lemma pass j l st x y a b : (j<k)%nat -> (l<6)%nat ->
 live (request n s t m j) (fst(s j)) st x y (arg l) (emit l) a b ->
 live (GprIqDispatch.route s t m j) (fst(s j)) st x y (arg l) (emit l) a b.
Proof.
 intros J B [V [R U]]. exact (conj V (conj (selected j l J B V R) U)).
Qed.
Lemma forwarded j st x y p o : (j<k)%nat ->
 launch (request n s t m j) (fst(s j)) st x y p o ->
 launch (GprIqDispatch.route s t m j) (fst(s j)) st x y p o.
Proof.
 intros J X. destruct X as [H D|H D|H D|H D|H|H].
 - apply lane0;[|exact D]. exact (pass j 0%nat st x y _ _ J ltac:(lia) H).
 - apply lane1;[|exact D]. exact (pass j 1%nat st x y _ _ J ltac:(lia) H).
 - apply lane2;[|exact D]. exact (pass j 2%nat st x y _ _ J ltac:(lia) H).
 - apply lane3;[|exact D]. exact (pass j 3%nat st x y _ _ J ltac:(lia) H).
 - apply lane4. exact (pass j 4%nat st x y _ _ J ltac:(lia) H).
 - apply lane5. exact (pass j 5%nat st x y _ _ J ltac:(lia) H).
Qed.
End Slot.
Theorem reduce init env s k i :
 DutTrace.legal init env s k ->
 (RobPhysical.index (fst(s k)) i<128)%nat ->
 dispatch (request (RobPhysical.index (fst(s k)) i)) s k i ->
 dispatch GprIqDispatch.route s k i.
Proof.
 intros L N [Z R]. split;[exact Z|]. intros t m A p B C.
 destruct (R _ _ A p B C) as [G [U V]]. split;[exact G|]. split.
 - intros w l r W X Y.
   exact (forwarded _ _ _ _ _ _ _ L N A (Nat.pred p) _ _ _ _ _ ltac:(lia) (U _ _ _ W X Y)).
 - intros j J H. destruct (V j J H) as [P Q]. split;[exact P|].
   intros w l r W X. pose proof (proj1 H).
   exact (forwarded _ _ _ _ _ _ _ L N A (Nat.pred j) _ _ _ _ _ ltac:(lia) (Q _ _ _ W X)).
Qed.
End PipelineInteger.
