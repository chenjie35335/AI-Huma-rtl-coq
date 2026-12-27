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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutExLoadAgCheck HumaDutStq.
From Huma Require Import HumaDutStateNextPush HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPushGate HumaDutStateNextPriority HumaDutStateNextCondition
 HumaDutStateNextStep LatestVisibleWrite HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutStateNextPushEnable HumaDutRobDoneBase HumaDutRobDoneTally
 HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStateNextPushIndex.
Module StateNextPushRank.
Import Frame NativeStore Bus LoadLogic StateNextPush StateNextPushGate StateNextPushIndex Select.
Definition position st i:=(word st 256300+rank st i) mod 128.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma widen w n e x :0<w -> 0<n<2^32 -> good d st n e x ->
 ev d st (join (w+n) n (RV.lit w 0) e)=value (w+n) x.
Proof.
 intros W N [Y E]. pose proof (join_value d st w n (RV.lit w 0) e 0 x W N eq_refl E) as J.
 rewrite (Done.joined w n 0 x W (proj1 N) ltac:(split;[lia|apply Z.pow_pos_nonneg;lia]) Y),Z.mul_0_l,Z.add_0_l in J. exact J.
Qed.
Lemma pulse i n : (n<8)%nat ->
 ev d st (term i n)=value 4 (if Nat.ltb n i then Z.b2z (frees st n) else 0).
Proof.
 intro N. unfold term. destruct (Nat.ltb n i);[|reflexivity].
 pose proof (proj1 (forallb_forall _ _) (proj1 (decode 0 ltac:(lia))) n ltac:(apply in_seq;lia)) as C.
 unfold check_lane in C. apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [C _].
 apply andb_true_iff in C as [_ C]. pose proof (MatchExtract.valid _ _ _ C) as V.
 apply (widen 3 1 _ _ ltac:(lia) ltac:(lia)). split.
 - destruct (frees _ _);cbn;lia.
 - exact (tap_bit _ _ H _ _ _ (proj1 V)).
Qed.
Lemma counted i n:(i<=8)%nat -> (n<=8)%nat ->
 good d st 4 (partial i n) (rank st (Nat.min n i)).
Proof.
 intro I. induction n as [|n IH];intro N;[split;[cbn [Nat.min];unfold rank;cbn [RobTally.tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 pose proof (pulse i n N) as V.
 assert (K:0<=rank st (Nat.min (S n) i)<2^4).
 { pose proof (RobTally.range (frees st) (Nat.min (S n) i)). unfold rank. lia. }
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ (proj1 (rows _ I) n N)).
 apply Pack.resize_same;[lia|exact K|]. unfold ev,add. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
 set (x:=rank st (Nat.min n i)) in *. set (y:=if Nat.ltb n i then Z.b2z (frees st n) else 0).
 assert (Y:0<=y<2^4) by (unfold y;destruct (Nat.ltb n i),(frees st n);cbn;lia).
 change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (rank st (Nat.min (S n) i))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). unfold x,y,rank.
 destruct (Nat.ltb n i) eqn:D.
 - apply Nat.ltb_lt in D. rewrite !Nat.min_l by lia. reflexivity.
 - apply Nat.ltb_ge in D. rewrite !Nat.min_r by lia. now rewrite Z.add_0_r.
Qed.
Lemma pointer_value i:(i<=8)%nat -> word st (pointer i)=position st i.
Proof.
 intro I. pose proof (counted i 8 I ltac:(lia)) as G. rewrite Nat.min_r in G by lia.
 pose proof (widen 3 4 _ _ ltac:(lia) ltac:(lia) G) as V.
 destruct (good_tap d st H 7 (Tap 256300 7 None 863 218) ltac:(lia) ltac:(split;[vm_compute;auto|reflexivity])) as [X A].
 change (ev d st (node 256300)=value 7 (word st 256300)) in A.
 change (0<=word st 256300<128) in X.
 pose proof (proj2 (rows _ I)) as T.
 assert (Y:0<=rank st i<128) by (destruct G;lia).
 assert (R:rd d st (pointer i)=value 7 (position st i)).
 { apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,advance,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V,A. change (3+4) with 7 in V. rewrite A,V.
   change (value 7 (Z.land (((word st 256300 mod 128+rank st i mod 128) mod 128) mod 128) (Z.ones 7))=value 7 (position st i)).
   rewrite Z.land_ones by lia. change (2^7) with 128. rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity. }
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ T)).
 unfold word at 1. rewrite R. reflexivity.
Qed.
End Run.
End StateNextPushRank.
