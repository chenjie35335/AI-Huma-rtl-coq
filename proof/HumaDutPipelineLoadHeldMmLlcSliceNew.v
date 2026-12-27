From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutStore HumaDutArbBus HumaDutStqWrite.
Module PipelineLoadHeldMmLlcSlice.
Import ArbBus StqWrite.
Definition line k p n:=Wire 46 (Tap k 46 None p n).
Definition first:=Cat (Cat (line 276964 501 105) (line 276958 501 103)) (Cat (line 276952 501 102) (line 276946 501 101)).
Definition last:=Cat (Cat (line 276897 503 698) (line 276896 775 412)) (Cat (line 276895 503 700) (line 276894 503 704)).
Lemma cert:valid first /\ valid last.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma flush x y z:
 cut (parts x (parts y z 46 46) 92 92) 1 4=cut z 1 4.
Proof.
 rewrite (cut_split _ _ 92 92 1 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 change (cut (parts y z 46 46) 1 4=cut z 1 4).
 rewrite (cut_split _ _ 46 46 1 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity.
Qed.
Lemma low x:cut (cut x 0 46) 1 4=cut x 1 4.
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
 change (Z.land (Z.land (Z.shiftr x 1) 35184372088831) 15 = Z.land (Z.shiftr x 1) 15).
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Definition mark:=Tap 194599 6 (Some 3) 487 88.
Lemma kept d st (H:observed d st) (U:routed d st):
 cut (word st 277041) 1 4=0 -> flag st 194603=true -> cut (word st 276946) 1 4=0.
Proof.
 intros C S.
 assert (E:word st 276946=word st 276945).
 { destruct (PhysicalPc.get d st H 276945 46 492 363 ltac:(vm_compute;auto)) as [W T].
   pose proof (tap_bit d st H 194603 485 188 ltac:(vm_compute;auto)) as X. rewrite S in X.
   exact (MatchFtqBus.same _ _ 276946 46 _ (conj W (Select.mux_value d st H 276946 46 501 101 (node 194603)
     276945 366505 _ ltac:(vm_compute;reflexivity) ltac:(lia) W X T (U 366505 1%nat 1901%nat ltac:(vm_compute;reflexivity))))). }
 rewrite E.
 pose proof (RobFlags.bit_at d st H mark ltac:(vm_compute;repeat constructor;discriminate)) as B.
 destruct (good_tap d st H 46 (Tap 277041 184 (Some 0) 470 675) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [J Y].
 set (b:=pick st 1 mark =? 1) in *.
 assert (A:word st 276945=if b then 0 else cut (word st 277041) 0 46).
 { apply (MatchFtqBus.same d st _ 46). split.
   - destruct b;[split;[lia|apply Z.pow_pos_nonneg;lia]|exact J].
   - apply (compute _ _ H 276945 46 492 363 (VExprCond (tap_expr 1 mark) (RV.lit 46 0)
      (tap_expr 46 (Tap 277041 184 (Some 0) 470 675))) _ ltac:(vm_compute;reflexivity)).
     apply resize_same;[lia|destruct b;[split;[lia|apply Z.pow_pos_nonneg;lia]|exact J]|].
     unfold ev. cbn [evalExpr]. fold (ev d st). rewrite B,Y. destruct b;reflexivity. }
 rewrite A. destruct b;[reflexivity|rewrite low;exact C].
Qed.
Definition packet := NativeStore.join 46 13
  (NativeStore.join 33 32 (RV.lit 1 1) (node 194048))
  (NativeStore.join 13 5 (node 194051) (RV.lit 5 1)).
Definition raw st:=parts (parts 1 (word st 194048) 1 32) (parts (word st 194051) 1 8 5) 33 13.
Lemma packet_good d st (H:observed d st):good d st 46 packet (raw st).
Proof.
 split;[apply ArbBus.range;lia|].
 apply (join_value d st 33 13);try lia.
 - apply (join_value d st 1 32);try lia;[reflexivity|].
   exact (proj2 (PhysicalPc.get d st H 194048 32 16 162 ltac:(vm_compute;auto))).
 - apply (join_value d st 8 5);try lia;[|reflexivity].
   exact (proj2 (PhysicalPc.get d st H 194051 8 102 724 ltac:(vm_compute;auto))).
Qed.
Lemma zero d st b (H:observed d st) (U:routed d st) (R:rd d st 2=NativeStore.value 1 (Z.b2z b))
 (C:cut (word st 277041) 1 4=0):cut (word st 276787) 1 4=0.
Proof.
 rewrite (ArbBus.driven d st last 276787 776 5 b H R (proj2 cert) ltac:(change (0<184);lia) ltac:(vm_compute;reflexivity)).
 destruct b;[|reflexivity].
 cbn [val last line width pick offset key]. rewrite flush.
 pose proof (MatchFtqBus.same d st 276894 46 _ (LoadLogic.mux d st H 276894 503 704 46 194619 packet
   (tap_expr 46 (Tap 276969 184 (Some 0) 501 528)) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
   (tap_bit d st H 194619 502 812 ltac:(vm_compute;auto)) (packet_good _ _ H)
   (good_tap d st H 46 (Tap 276969 184 (Some 0) 501 528) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as A.
 change (cut (word st 276894) 1 4=0). rewrite A. destruct (flag st 194619).
 - unfold raw. rewrite (cut_split _ _ 33 13 1 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
   change (cut (parts (word st 194051) 1 8 5) 1 4=0).
   rewrite (cut_split _ _ 8 5 1 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity.
 - change (cut (cut (word st 276969) 0 46) 1 4=0). rewrite low.
   rewrite (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H 276969 501 528 184 194603 (expr first)
      (node 277041) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia)
      (tap_bit d st H 194603 485 188 ltac:(vm_compute;auto)) (ArbBus.evaluate d st first H (proj1 cert))
      (PhysicalPc.get d st H 277041 184 470 675 ltac:(vm_compute;auto)))).
   destruct (flag st 194603) eqn:S;[|exact C].
   cbn [val first line width pick offset key]. rewrite flush. exact (kept d st H U C S).
Qed.
End PipelineLoadHeldMmLlcSlice.
