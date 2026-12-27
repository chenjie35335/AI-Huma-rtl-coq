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
Module StateNextRelease.
Import Frame NativeStore Bus LoadLogic StateNextPush StateNextPushIndex StateNextPushRank
 StateNextPool StateNextPushGate StateNextPushPayload StateNextPushEvent.
Definition gate i:=nth i [183879;184127;184483;184777;185078;185428;185730;186018] 0.
Definition balance i:=nth i [183877;184122;184472;184771;185066;185418;185729;186016] 0.
Lemma lines i:(i<8)%nat ->
 row_at cells 357 (322+i)=Some (assignment (release i) 1 (VExprBinOp VBinBAnd (tap_expr 1 (Dest.live i)) (node (gate i)))) /\
 row_at cells 356 (182+i)=Some (assignment (gate i) 1 (VExprUniOp VUniNot (node (balance i)))) /\
 located 355 (360+i) (balance i) 8.
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Lemma decision d st i:observed d st -> (i<8)%nat ->
 frees st i = Reclaim.enabled st i && (word st (balance i)=?0).
Proof.
 intros H I. destruct (lines i I) as (A & B & C).
 destruct (typed _ _ H _ _ _ _ C) as [Y [x [X V]]]. rewrite V in Y.
 assert (R:PhysicalGuard.read d st (gate i) (word st (balance i)=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in Y. rewrite Y. unfold word. rewrite V.
   change (value 1 (Z.land ((Z.b2z (x mod 256 =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (x=?0))).
   rewrite (Z.mod_small x 256 X). destruct (x=?0);reflexivity. }
 pose proof (RobFlags.bit_at _ _ H _ (proj1 (proj2 (proj2 (DestTrace.verified _ I))))) as L.
 rewrite <-(Reclaim.permission d st H _ I).
 apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ A).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in L. rewrite L.
 unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in R. rewrite R.
 change (pick st 1 (Dest.live i)) with (bitSlice (word st 183667) (Z.of_nat i) (Z.of_nat i+1)).
 destruct (bitSlice _ _ _=?1),(word _ _=?0);reflexivity.
Qed.
Lemma retirement d st i:observed d st -> (i<8)%nat -> frees st i=true ->
 EdgeRetire.rob_valid st i=1 /\ RobFlags.on st i 85=true /\ RobFlags.exceptions st i=false /\
 CsrIrq.taken st=false /\ word st (balance i)=0.
Proof.
 intros H I. rewrite (decision _ _ _ H I). unfold Reclaim.enabled.
 rewrite (RobFlags.evaluate _ _ H _ _ I (RobFlags.checked _ I)).
 unfold RobFlags.allowed,RobFlags.retire. rewrite !andb_true_iff,!negb_true_iff,!Z.eqb_eq. tauto.
Qed.
End StateNextRelease.
