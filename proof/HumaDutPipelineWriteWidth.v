From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutRobDoneBase.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic HumaDutStqWrite HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStq HumaDutStqWrite HumaDutRobDoneTally.
From Huma Require Import HumaDutGprIqCapacity HumaDutNpcDeepPickSpace HumaDutMatchFtqLogic
 HumaDutMatchFtqEdge HumaDutLoadAddress.
From Huma Require Import HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqRequest.
Module PipelineWriteWidth.
Import ReadZero NpcDeepPickSpace MatchFtqBus.
Definition available st:=word st 26917.
Definition limit st:=if Z.gtb (available st) 6 then 6 else available st.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma capped : G 7 (node 22101) (limit st).
Proof.
 assert (A:G 7 (node 26917) (available st)) by exact (PhysicalPc.get _ _ H 26917 7 360 434 ltac:(vm_compute;auto)).
 assert (T:B 22100 (Z.gtb (available st) 6)).
 { assert (P:drives (L 22100 365 94) 1 (VExprBinOp VBinGt (node 26917) (RV.lit 7 6))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ P). destruct A as [R V].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (available st mod 2^7) 6) mod 2) mod 2) 1) =
     value 1 (Z.b2z (Z.gtb (available st) 6))).
   rewrite (Z.mod_small _ _ R). destruct (Z.gtb _ _);reflexivity. }
 assert (P:drives (L 22101 377 76) 7 (VExprCond (node 22100) (RV.lit 7 6) (node 26917))) by (vm_compute;reflexivity).
 exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 6 _ P ltac:(lia) T ltac:(split;[lia|reflexivity]) A).
Qed.
Lemma bounded : limit st<=6.
Proof.
 unfold limit. rewrite Z.gtb_ltb. destruct (Z.ltb_spec 6 (available st));lia.
Qed.
Lemma room i : (6<=i<8)%nat -> B (id (kd (lane i))) (NpcDeepLdIqRank.rank st i <? limit st).
Proof.
 intro I. assert (P:drives (kd (lane i)) 1 (VExprBinOp VBinLt (join 7 4 (RV.lit 3 0) (node (Stq.id (NpcDeepLdIqRank.acc i 7)))) (node 22101))) by (do 6 (destruct i;[lia|]);do 2 (destruct i;[vm_compute;reflexivity|]);lia).
 set (x:=NpcDeepLdIqRank.rank st i).
 assert (T:G 4 (node (Stq.id (NpcDeepLdIqRank.acc i 7))) x) by exact (NpcDeepLdIqRank.total d st H i ltac:(lia)).
 pose proof (LoadAddress.combine d st 3 4 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity]) T) as V.
 rewrite Done.joined in V by (try lia;exact (proj1 T)).
 change (G 7 (join 7 4 (RV.lit 3 0) (node (Stq.id (NpcDeepLdIqRank.acc i 7)))) x) in V.
 destruct V as [X Y]. destruct capped as [C D].
 apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in Y,D. rewrite Y,D.
 change (value 1 (Z.land ((Z.b2z ((x mod 2^7) <? (limit st mod 2^7)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (x <? limit st))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ C). destruct (_ <? _);reflexivity.
Qed.
Lemma fourth a b c u e :
 atwidth a 1 -> atwidth b 1 -> atwidth c 1 -> atwidth u 1 -> atwidth e 1 ->
 exists x,G 5 (GprIqCapacity.five a b c u e) x /\ Z.testbit x 1=flag st (id u).
Proof.
 intros A B C D E.
 assert (pin:forall p,atwidth p 1 -> G 1 (op p) (Z.b2z (flag st (id p)))).
 { intros p P. split;[destruct (flag _ _);cbn;lia|exact (tap_bit d st H _ _ _ P)]. }
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (pin b B) (pin c C)) as X.
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (pin u D) (pin e E)) as Y.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) X Y) as R.
 pose proof (LoadAddress.combine d st 1 4 _ _ _ _ ltac:(lia) ltac:(lia) (pin a A) R) as T.
 eexists. split;[exact T|].
 destruct (flag st (id a)), (flag st (id b)), (flag st (id c)), (flag st (id u)), (flag st (id e));reflexivity.
Qed.

Lemma propagate a b c P : step a b c -> Done.implies_one d st (id a) P ->
 Done.implies_one d st (id c) P.
Proof. intros [A D] Y. exact (Done.gate _ _ H _ _ _ _ _ _ _ _ Y A D). Qed.
Lemma capacity i : (6<=i<8)%nat -> RobEnqueue.active st i ->
 StqWrite.flag_of st (NpcDeepLdIqRequest.fire i)=true ->
 NpcDeepLdIqRank.rank st i < limit st.
Proof.
 intros I [_ A] O.
 destruct (ports i ltac:(lia)) as (a&b&c&e&f&r&s&t&u&v&C&D&E&[W T]&K&S1&S2&S3&S4&S5&M&N&_).
 set (p:=lane i) in *.
 assert (Pass:flag st (id (kaccept p))=true).
 { assert (Q:Done.implies_one d st (id (kg0 p)) (flag st (id (kaccept p))=true)).
   { exists (flag st (id (ktick p)) && flag st (id (kaccept p))). split.
     - exact (CsrIrq.land _ _ H _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ K) (tap_bit _ _ H _ _ _ W)).
     - intro Y. exact (proj2 (proj1 (andb_true_iff _ _) Y)). }
   destruct (propagate _ _ _ _ S5 (propagate _ _ _ _ S4 (propagate _ _ _ _ S3
     (propagate _ _ _ _ S2 (propagate _ _ _ _ S1 Q))))) as [h [V L]].
   apply L. rewrite <- (ReadRoute.bit_value _ _ _ _ V),M. exact (proj1 (proj1 (andb_true_iff _ _) A)). }
 destruct (fourth _ _ _ _ _ a b c e f) as [x [X Bx]].
 destruct (fourth _ _ _ _ _ r s t u v) as [y [Y By]].
 assert (L:G 5 (RV.resize 5 (need p)) y).
 { split;[exact (proj1 Y)|]. exact (Pack.resize_same d st 5 (need p) y ltac:(lia) (proj1 Y) (proj2 Y)). }
 pose proof (wiring d st H _ _ _ _ _ _ C ltac:(lia) (invert d st 5 _ _ L)) as F.
 pose proof (wiring d st H _ _ _ _ _ _ D ltac:(lia) (set_bits d st 5 ltac:(lia) _ _ _ _ X F)) as G0.
 pose proof (GprIqCapacity.full d st H (id (kaccept p)) (ReadZero.page (kaccept p)) (idx (kaccept p)) _ _ E G0 Pass) as J.
 apply (f_equal (fun z=>Z.testbit z 1)) in J. cbn beta in J.
 assert (N1:id (ku (lane i))=Stq.id (NpcDeepLdIqRequest.fire i)) by (do 6 (destruct i;[lia|]);do 2 (destruct i;[reflexivity|]);lia).
 unfold p in Bx,By. rewrite Z.lor_spec,MatchFtqEdge.invert_bit,Bx,By,N1 in J by lia.
 change (flag st (Stq.id (NpcDeepLdIqRequest.fire i))=true) in O.
  rewrite O,orb_false_r,(ReadRoute.bit_value _ _ _ _ (room _ I)) in J.
 apply Z.ltb_lt. exact J.
Qed.
Lemma fits i : RobEnqueue.active st i ->
 StqWrite.flag_of st (NpcDeepLdIqRequest.fire i)=true ->
 (Z.to_nat (NpcDeepLdIqRank.rank st i)<6)%nat.
Proof.
 intros A F. pose proof (proj1 A) as I. destruct (Nat.lt_ge_cases i 6).
 - unfold NpcDeepLdIqRank.rank. pose proof (RobTally.range (NpcDeepLdIqRank.req st) i). lia.
 - pose proof (capacity i ltac:(lia) A F). pose proof bounded. lia.
Qed.
End Circuit.
End PipelineWriteWidth.
