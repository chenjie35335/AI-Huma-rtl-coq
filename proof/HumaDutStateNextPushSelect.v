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
From Huma Require Import HumaDutReadZero HumaDutStateNextMap HumaDutDest.
From Huma Require Import HumaDutStateNextPushTree HumaDutStateNextPushEnable.
Module StateNextPushSelect.
Import Frame NativeStore Bus StateNextPush StateNextPool MatchExtract ReadZero StateNextMap StateNextPushTree.
Local Opaque pages get matrix.
Lemma inverse_ok l j : test_inv (pages ps) l j=true -> drives l 8 (inverse j).
Proof.
 unfold test_inv. destruct (get _ _ _) as [[k w [] [r|] e]|] eqn:E;try discriminate.
 destruct e as [| | | | | | | | | | | | | |g q z| |];try discriminate.
 destruct g;try discriminate. destruct q as [| | | | | | | | | | |m h| | | | |];try discriminate.
 destruct h as [| | | | | | | | | | | |u y| | | |];try discriminate.
 destruct u;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[K W] M] Z] A]. apply ExDivShape.same_ok in M,Z,A. subst k w m z y.
 exact (MatchExtract.lookup _ _ _ _ E).
Qed.
Lemma ok l w y:line (pages ps) l w y=true -> drives l w y.
Proof. intro X. exact (MatchExtract.lookup _ _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ X)). Qed.
Lemma tree j:0<=j<128 ->
 drives (inv j) 8 (inverse j) /\ drives (inc j) 8 (increment j) /\ drives (lo j) 8 (lowest j) /\
 (forall i,(i<8)%nat -> drives (part j i) 7 (masked j i)) /\
 (forall i,(i<7)%nat -> drives (result j (S i)) 7 (merge j i)) /\ id (result j 7)=update j.
Proof.
 intro J. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat j) ltac:(apply in_seq;lia)) as V.
 unfold valid in V. rewrite Z2Nat.id in V by lia. rewrite !andb_true_iff,Z.eqb_eq in V.
 destruct V as [[[[[A B] C] D] E] F]. split;[exact (inverse_ok _ _ A)|].
 split;[exact (MatchExtract.lookup _ _ _ _ (StateNextPushIndex.matches_ok _ _ _ _ _ _ B))|].
 split;[exact (ok _ _ _ C)|]. split.
 - intros i I. exact (ok _ _ _ (proj1 (forallb_forall _ _) D i ltac:(apply in_seq;lia))).
 - split;[|exact F]. intros i I. exact (ok _ _ _ (proj1 (forallb_forall _ _) E i ltac:(apply in_seq;lia))).
Qed.
Import Pack StateNextPriority StateNextPushGate.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma priority_value j:0<=j<128 ->
 ev d st (op (lo j))=value 8 (firstbit (req (pulse st j))).
Proof.
 intro J. pose proof (StateNextPushEnable.vector_ok _ _ _ H J) as Q.
 destruct (tree j J) as (Inv & Inc & Low & _).
 pose proof (proj1 (priority (pulse st j))) as B.
 unfold inverse in Inv. unfold increment in Inc. unfold lowest in Low.
 set (z:=req (pulse st j)) in *.
  assert (I : ev d st (op (inv j)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as T.
    unfold ev in *. cbn [evalExpr]. now rewrite T. }
  assert (A : ev d st (op (StateNextPushTree.inc j)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  apply (compute _ _ H _ _ _ _ _ _ Low).
    unfold ev,land,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q,A.
    change (value 8 (Z.land ((Z.land (z mod 256 mod 256) (inc z mod 256 mod 256)) mod 256 mod 256) (Z.ones 8)) =
            value 8 (firstbit z)).
    unfold firstbit,inc. rewrite Z.land_ones by lia. change (2^8) with 256.
    rewrite !Zmod_mod, (Z.mod_small _ _ B).
    replace 256 with (2^8) by reflexivity.
    rewrite <- Z.land_ones, <- Z.land_assoc, Z.land_ones by lia. now rewrite Zmod_mod.
Qed.
End Circuit.
End StateNextPushSelect.
