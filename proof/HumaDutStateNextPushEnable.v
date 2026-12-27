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
Module StateNextPushEnable.
Import StateNextStep.
Import Frame NativeStore Bus LoadLogic StateNextPool StateNextPush StateNextPushGate StateNextPriority.
Lemma vector_ok d st j:observed d st -> 0<=j<128 ->
 ev d st (vector j)=value 8 (req (pulse st j)).
Proof.
 intros H J.
 assert (A:forall i,(S i<8)%nat -> ev d st (StateNextPush.two j i)=value 2 (two (pulse st j) i)).
 { intros i I. exact (Pack.evaluate_join d st 1 (node (hit j i)) (node (hit j (S i))) (reqbit (pulse st j) i) (reqbit (pulse st j) (S i)) ltac:(lia)
    (lane _ _ _ i H J ltac:(lia)) (lane _ _ _ (S i) H J I)). }
 assert (B:forall i,(S (S (S i))<8)%nat ->
  ev d st (join 4 2 (StateNextPush.two j i) (StateNextPush.two j (S (S i))))=
  value 4 (Pack.both 2 (two (pulse st j) i) (two (pulse st j) (S (S i))))).
 { intros i I. exact (Pack.evaluate_join _ _ 2 _ _ _ _ ltac:(lia) (A i ltac:(lia)) (A _ I)). }
 exact (Pack.evaluate_join _ _ 4 _ _ _ _ ltac:(lia) (B 0%nat ltac:(lia)) (B 4%nat ltac:(lia))).
Qed.
Lemma selected d st j:observed d st -> 0<=j<128 ->
 flag st (enable j)=exists_hit (find (pulse st j) (newest 8)).
Proof.
 intros H J. destruct (priority (pulse st j)) as [B [W _]]. rewrite <-W.
 pose proof (vector_ok _ _ _ H J) as V. apply (ReadRoute.bit_value d st).
 apply (compute _ _ H _ _ _ _ _ _ (proj2 (StateNextPushGate.decode _ J))).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
 set (z:=req (pulse st j)) in *.
 change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =?0)) mod 2) mod 2) 1)=
   value 1 (Z.b2z (negb (z=?0)))).
 rewrite (Z.mod_small _ _ B). destruct (z=?0);reflexivity.
Qed.
Theorem enabled d st j:observed d st -> 0<=j<128 ->
 (flag st (enable j)=true <-> exists i,(i<8)%nat /\ flag st (release i)=true /\ word st (addr i)=j).
Proof.
 intros H J. rewrite (selected _ _ _ H J). destruct (find _ _) as [i|] eqn:T.
 - split;[|reflexivity]. intros _. apply find_some in T as [I A].
   unfold pulse in A. rewrite andb_true_iff,Z.eqb_eq in A.
   exists i. split;[cbn [newest In] in I;intuition lia|exact A].
 - split;[discriminate|]. intros (i & I & A & B).
   pose proof (find_none _ _ T i ltac:(cbn [newest In];intuition lia)) as X.
   unfold pulse in X. rewrite A,B,Z.eqb_refl in X. discriminate.
Qed.
End StateNextPushEnable.
