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
From Huma Require Import HumaDutStateNextPushSelect HumaDutStateNextMerge HumaDutWbBase.
From Huma Require Import HumaDutStateNextPushPayload HumaDutStateNextPushSpan HumaDutStateNextPushRank
 HumaDutStateNextPoolStep.
From Huma Require Import HumaDutReclaim HumaDutCsrIrq HumaDutRobFlags HumaDutDestTrace HumaDutPriority
 HumaDutRobDonePhysical HumaDutRobDoneIndex HumaDutRobDoneCapacity HumaDutStateNextPushEvent HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextRelease HumaDutRobDoneDispatch.
Module StateNextBalance.
Import Frame NativeStore Bus LoadLogic StateNextPushIndex StateNextPushRank Select StateNextRelease.
Definition base i:=nth i [183869;184111;184460;184769;185054;185403;185727;186012] 0.
Definition plus i:=nth i [183767;184032;184350;184702;184946;185320;185714;185897] 0.
Definition minus i:=nth i [183830;184078;184416;184747;185012;185363;185722;185989] 0.
Definition subtotal i:=nth i [183873;184116;184466;184770;185061;185412;185728;186013] 0.
Definition a i:=Tap (base i) 3 None 250 (251+17*i).
Definition b i:=Tap (plus i) 4 None 348 (if Nat.eqb i 0 then 267 else 266+2*i).
Definition c i:=Tap (minus i) 4 None (if Nat.eqb i 0 then 346 else 348) (if Nat.eqb i 0 then 177 else 267+2*i).
Definition widen4 k:=join 8 4 (RV.lit 4 0) (node k).
Definition extended i:=join 8 3 (RV.lit 5 0) (node (base i)).
Lemma wires i:(i<8)%nat ->
 proper 3 (a i) /\ proper 4 (b i) /\ proper 4 (c i) /\
 row_at cells 352 (220+i)=Some (assignment (subtotal i) 8 (VExprBinOp VBinAdd (extended i) (widen4 (plus i)))) /\
 row_at cells 355 (360+i)=Some (assignment (balance i) 8 (VExprBinOp VBinSub (node (subtotal i)) (widen4 (minus i)))).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma subtract a b x y k p n :
  row_at cells p n = Some (assignment k 8 (VExprBinOp VBinSub a b)) ->
  G 8 a x -> G 8 b y -> G 8 (node k) ((x-y) mod 256).
Proof.
  intros T [X A] [Y V]. split;[apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
  change (value 8 (Z.land (((x mod 2^8 - y mod 2^8) mod 2^8) mod 2^8) (Z.ones 8))
          = value 8 ((x-y) mod 2^8)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma zero i:(i<8)%nat ->
 (word st (balance i)=0 <-> word st (base i)+word st (plus i)=word st (minus i)).
Proof.
 intro I. destruct (wires _ I) as (A&B&C&E&F).
 pose proof (good_tap d st H 3 _ ltac:(lia) A) as X.
 pose proof (good_tap d st H 4 _ ltac:(lia) B) as Y.
 pose proof (good_tap d st H 4 _ ltac:(lia) C) as Z.
 change (G 3 (node (base i)) (word st (base i))) in X.
 change (G 4 (node (plus i)) (word st (plus i))) in Y.
 change (G 4 (node (minus i)) (word st (minus i))) in Z.
 pose proof (widen d st 5 3 _ _ ltac:(lia) ltac:(lia) X) as X'.
 pose proof (widen d st 4 4 _ _ ltac:(lia) ltac:(lia) Y) as Y'.
 pose proof (widen d st 4 4 _ _ ltac:(lia) ltac:(lia) Z) as Z'.
 destruct X as [X _],Y as [Y _],Z as [Z _].
 pose proof (RobDispatch.plus d st H _ _ (word st (base i)) (word st (plus i)) _ _ _ E
  (conj (ltac:(lia):0<=word st (base i)<2^8) X') (conj (ltac:(lia):0<=word st (plus i)<2^8) Y')) as P.
 rewrite Z.mod_small in P by lia.
 destruct (subtract _ _ _ (word st (minus i)) _ _ _ F P (conj (ltac:(lia):0<=word st (minus i)<2^8) Z')) as [_ R].
 change (rd d st (balance i)=value 8 ((word st (base i)+word st (plus i)-word st (minus i)) mod 256)) in R.
 rewrite Frame.read_eq in R by exact (proj1 (Frame.lookup _ _ H _ _ _ F)).
 unfold word at 1. rewrite R.
 change ((word st (base i)+word st (plus i)-word st (minus i)) mod 256=0 <-> word st (base i)+word st (plus i)=word st (minus i)).
 split; [intros Q;pose proof (Z.div_mod (word st (base i)+word st (plus i)-word st (minus i)) 256 ltac:(lia));lia|intros Q;rewrite Q,Z.sub_diag;reflexivity].
Qed.
Lemma release_iff i:(i<8)%nat -> (frees st i=true <->
 Reclaim.enabled st i=true /\ word st (base i)+word st (plus i)=word st (minus i)).
Proof. intro I. rewrite (decision _ _ _ H I),andb_true_iff,Z.eqb_eq,(zero _ I). tauto. Qed.
End Run.
End StateNextBalance.
