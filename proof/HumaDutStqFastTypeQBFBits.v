From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
Module StqFastTypeQBFBits.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).

Definition pf st src:=match src with
 | Start q=>flag st (id (c (flags q)))
 | Next l=>Z.testbit (word st (id l)) 1 end.
Definition old src:=match src with
 | Start q=>op (c (flags q))
 | Next l=>tap_expr 1 (t l 7 1) end.
Lemma low x y w n:1<n -> Z.testbit (parts x y w n) 1=Z.testbit y 1.
Proof.
 intro N. unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma cat x y : atwidth x 3 -> four net y ->
 exists v, good d st 7 (union x y) v /\ Z.testbit v 1=flag st (id (c y)).
Proof.
 intros P (A&B&C&D).
 pose proof (LoadAddress.combine d st 1 1 (op (a y)) (op (b y)) _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get d st H _ _ _ _ A) (PhysicalPc.get d st H _ _ _ _ B)) as X.
 pose proof (LoadAddress.combine d st 1 1 (op (c y)) (op (e y)) _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get d st H _ _ _ _ C) (PhysicalPc.get d st H _ _ _ _ D)) as Y.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) X Y) as U.
 eexists. split;[exact (LoadAddress.combine d st 3 4 (op x) _ _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ P) U)|].
 rewrite !low by lia.
 unfold flag. destruct (bool1 _ (proj1 (PhysicalPc.get d st H _ _ _ _ C))) as [a ->].
 destruct (bool1 _ (proj1 (PhysicalPc.get d st H _ _ _ _ D))) as [b ->].
 destruct a,b;reflexivity.
Qed.
Lemma before src: ready src -> exists x,good d st 7 (whole src) x /\ Z.testbit x 1=pf st src.
Proof.
 intro T. destruct src as [q|l].
 - exact (cat _ _ (proj1 T) (proj2 T)).
 - exists (word st (id l)). split;[exact (PhysicalPc.get _ _ H _ _ _ _ T)|reflexivity].
Qed.
Lemma previous src: ready src -> ev d st (old src)=value 1 (Z.b2z (pf st src)).
Proof.
 destruct src as [q|l].
 - intros [_ [_ [_ [C _]]]]. exact (tap_bit d st H _ _ _ C).
 - intro U. destruct (good_tap d st H 1 (t l 7 1) ltac:(lia) ltac:(split;[exact U|cbn;lia])) as [V E].
   cbn [old pf]. rewrite E. rewrite <- (Reclaim.extract _ 1 ltac:(lia)).
   change (value 1 (pick st 1 (t l 7 1))=value 1 (Z.b2z (pick st 1 (t l 7 1)=?1))).
   destruct (bool1 _ V) as [b ->]. destruct b;reflexivity.
Qed.
Lemma step src s k v z:
 ready src -> atwidth (cleared s) 3 -> four net (updated s) ->
 drives (c (updated s)) 1 (VExprBinOp VBinBOr (old src) v) ->
 drives (out s) 7 (VExprCond (node k) (union (cleared s) (updated s)) (whole src)) ->
 PhysicalGuard.read d st k (flag st k) -> ev d st v=value 1 (Z.b2z z) ->
 pf st (Next (out s))=pf st src || (flag st k && z).
Proof.
 intros T A F C D R Z.
 pose proof (previous _ T) as U.
 assert (W:PhysicalGuard.read d st (id (c (updated s))) (pf st src || z)).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in U,Z. rewrite U,Z.
   destruct (pf st src),z;reflexivity. }
 destruct (cat _ _ A F) as [x [X B]].
 destruct (before _ T) as [y [Y G]].
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) R X Y)) as S.
 cbn [pf]. rewrite S. destruct (flag st k);[rewrite B,(ReadRoute.bit_value _ _ _ _ W)|rewrite G];now rewrite ?orb_false_r.
Qed.
End Circuit.
End StqFastTypeQBFBits.
