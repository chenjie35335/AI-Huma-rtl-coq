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
Module StateNextPushGate.
Import Frame NativeStore Bus MatchExtract StateNextPush LoadLogic StateNextPool.
Local Opaque matrix pages get.
Lemma wire_ok pos k y : line (pages pages_used) pos k y=true ->
 row_at cells (fst pos) (snd pos)=Some (assignment k 1 y).
Proof.
 intro T. exact (MatchExtract.lookup _ _ _ _ (ExLoadAgCheck.line_ok _ _ _ _ _ T)).
Qed.
Lemma zero_ok pos k a :iszero (pages pages_used) pos k a=true ->
 row_at cells (fst pos) (snd pos)=Some (assignment k 1 (VExprUniOp VUniNot (node a))).
Proof.
 unfold iszero. destruct (get _ _ _) as [[j w [] [z|] e]|] eqn:E;try discriminate.
 destruct e as [| | | | | | | | | | | | | |op b c| |];try discriminate.
 destruct op;try discriminate. destruct b as [| | | | | | | | | | |m x| | | | |];try discriminate.
 destruct x as [| | | | | | | | | | | |u t| | | |];try discriminate.
 destruct u;try discriminate. destruct t;try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[-> ->] ->] X] Y].
 apply ExDivShape.same_ok in X,Y. subst m c. exact (MatchExtract.lookup _ _ _ _ E).
Qed.
Lemma decode j:0<=j<128 ->
 forallb (check_lane (pages pages_used) j) (seq 0 8)=true /\
 row_at cells (page (en j)) (index (en j))=Some (assignment (enable j) 1 (VExprUniOp VUniOr (vector j))).
Proof.
 intro J. pose proof (proj1 (forallb_forall _ _) StateNextPush.cert (Z.to_nat j) ltac:(apply in_seq;lia)) as Z.
 unfold check_slot in Z. rewrite Z2Nat.id in Z by lia. apply andb_true_iff in Z as [A B].
 exact (conj A (wire_ok _ _ _ B)).
Qed.
Definition pulse st j i:=flag st (release i) && (word st (addr i)=?j).
Lemma lane d st j i:observed d st -> 0<=j<128 -> (i<8)%nat ->
 PhysicalGuard.read d st (StateNextPush.hit j i) (pulse st j i).
Proof.
 intros H J I. pose proof (proj1 (forallb_forall _ _) (proj1 (decode _ J)) i ltac:(apply in_seq;lia)) as A.
 unfold check_lane in A. rewrite !andb_true_iff in A. destruct A as [[[P T] Z] B].
 pose proof (MatchExtract.valid _ _ _ P) as U. pose proof (MatchExtract.valid _ _ _ T) as F.
 pose proof (tap_bit _ _ H _ _ _ (proj1 F)) as R.
 destruct (good_tap _ _ H 7 _ ltac:(lia) U) as [X V].
 change (0<=word st (addr i)<128) in X.
 change (ev d st (node (addr i))=value 7 (word st (addr i))) in V.
 assert (G:PhysicalGuard.read d st (cmp j i) (word st (addr i)=?j)).
 { destruct (j=?0) eqn:D.
   - apply Z.eqb_eq in D. subst j. apply (compute _ _ H _ _ _ _ _ _ (zero_ok _ _ _ Z)).
     unfold ev,RV.resize,RV.cast;cbn [evalExpr]. unfold node. cbn [evalExpr]. unfold ev,node in V. cbn [evalExpr] in V. rewrite V.
     change (value 1 (Z.land ((Z.b2z (word st (addr i) mod 128 =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (word st (addr i)=?0))).
     rewrite (Z.mod_small _ _ X). destruct (word _ _ =?0);reflexivity.
   - apply (compute _ _ H _ _ _ _ _ _ (wire_ok _ _ _ Z)). unfold comparison. rewrite D.
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
     change (value 1 (Z.land ((Z.b2z (word st (addr i) mod 128 =? j mod 128) mod 2) mod 2) 1)=value 1 (Z.b2z (word st (addr i)=?j))).
     rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ J). destruct (word _ _ =?j);reflexivity. }
 change (PhysicalGuard.read d st (release i) (flag st (release i))) in R.
 apply (compute _ _ H _ _ _ _ _ _ (wire_ok _ _ _ B)).
 unfold pulse,ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold PhysicalGuard.read in R,G. rewrite R,G.
 destruct (flag _ _),(word _ _ =?j);reflexivity.
Qed.
End StateNextPushGate.
