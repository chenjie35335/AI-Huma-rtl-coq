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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQPins HumaDutStqFastTypeQHit HumaDutRobDoneEnqueue.
Module StqFastTypeQCursor.
Import StqFastTypeQPins StqFastTypeQHit RobTally.
Definition enabled st i := flag_of st (req i).
Definition count st := tally (enabled st).
Definition total st := count st 8%nat.
Definition start st := (word st 247224 + word st 247222) mod 64.
Definition counter i:=nth i (nilp::[(Pin 115964 464 616);(Pin 115966 465 400);(Pin 115967 468 188);(Pin 115968 471 242);(Pin 115969 473 499);(Pin 115970 475 467);(Pin 115971 478 589)]) nilp.
Definition count_expr i := match i with O => RV.lit 7 0 | S _ => ref (counter i) end.
Definition count_low i := match i with O => RV.lit 6 0 | S _ =>
  tap_expr 6 (Tap (id (counter i)) 7 (Some 0) (pg (counter i)) (ix (counter i))) end.
Definition qualified i := drives (counter (S i)) 7
  (VExprBinOp VBinAdd (count_expr i) (join 7 1 (RV.lit 6 0) (ref (req i)))).
Definition ptr_row i := drives (ptr i) 6 (VExprBinOp VBinAdd (node 117299) (count_low i)).
Lemma qualified_all i : (i<7)%nat -> qualified i.
Proof. do 7 (destruct i; [intro;vm_compute;reflexivity|]). lia. Qed.
Lemma ptr_all i : (i<8)%nat -> ptr_row i.
Proof. do 8 (destruct i; [intro;vm_compute;reflexivity|]). lia. Qed.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation E := (ev d st).
Local Notation R := (rd d st).
Lemma add6 k a b x y : drives k 6 (VExprBinOp VBinAdd a b) ->
  E a = value 6 x -> E b = value 6 y -> R (id k) = value 6 ((x+y) mod 64).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite X,Y.
  change (value 6 (Z.land (((x mod 64+y mod 64) mod 64) mod 64) (Z.ones 6))
          = value 6 ((x+y) mod 64)).
  rewrite Z.land_ones, !Z.mod_mod by lia. now rewrite <- Z.add_mod by lia.
Qed.
Lemma origin : R 117299 = value 6 (start st).
Proof.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247224 6 None 856 714) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as A.
  pose proof (proj2 (good_tap _ _ H 6 (Tap 247222 7 (Some 0) 856 712) ltac:(lia)
    ltac:(vm_compute;repeat constructor;discriminate))) as B.
  pose proof (add6 (Pin 117299 13 113) _ _ _ _ ltac:(vm_compute;reflexivity) A B) as G.
  change (R 117299 = value 6 ((word st 247224 + bitSlice (word st 247222) 0 6) mod 64)) in G.
  rewrite bitSlice_alt in G by lia. unfold bitSlice' in G.
  rewrite Z.pow_0_r,Z.div_1_r,Z.add_mod_idemp_r in G by lia. exact G.
Qed.
Lemma count_logic i : (i<8)%nat -> E (count_expr i) = value 7 (count st i).
Proof.
  induction i as [|i IH];intro N;[reflexivity|].
  specialize (IH ltac:(lia)). pose proof (flagbit _ _ H _ (request i ltac:(lia))) as A.
  assert (B : E (join 7 1 (RV.lit 6 0) (ref (req i))) = value 7 (Z.b2z (enabled st i))).
  { pose proof (join_value d st 6 1 (RV.lit 6 0) (ref (req i)) 0 (Z.b2z (enabled st i))
      ltac:(lia) ltac:(lia) eq_refl A) as W. destruct (enabled st i);exact W. }
  change (E (count_expr (S i)) = value 7 (count st i+Z.b2z (enabled st i))). apply (compute _ _ H _ _ _ _ _ _ (qualified_all i ltac:(lia))).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite IH,B.
  set (x:=count st i). set (y:=Z.b2z (enabled st i)).
  change (value 7 (Z.land (((x mod 128+y mod 128) mod 128) mod 128) (Z.ones 7))
          = value 7 (x+y)).
  pose proof (range (enabled st) i). fold (count st) in H0. fold x in H0. assert (0<=y<=1) by (unfold y;destruct (enabled st i);cbn;lia).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small x 128), (Z.mod_small y 128), !Z.mod_small by lia. reflexivity.
Qed.
Lemma low_logic i : (i<8)%nat -> E (count_low i) = value 6 (count st i).
Proof.
  intro N. destruct i as [|i];[reflexivity|].
  pose proof (count_logic _ N) as C.
  change (R (id (counter (S i))) = value 7 (count st (S i))) in C.
  unfold ev,count_low,tap_expr,node. cbn [offset key evalExpr]. unfold rd in C. rewrite C.
  set (x:=count st (S i)). pose proof (range (enabled st) (S i)). fold (count st) in H0. fold x in H0.
  assert (D:exists n, (n<8)%nat /\ x = Z.of_nat n) by (exists (Z.to_nat x);lia).
  destruct D as [n [M ->]]. do 8 (destruct n; [reflexivity|]). lia.
Qed.
Theorem assigned r : 0<=r<total st -> SqNextControl.fresh st ((start st+r) mod 64)=true.
Proof.
 intro R. destruct (RobEnqueue.onto (enabled st) 8%nat r R) as [i [I [B A]]].
 apply (allocated d st H ((start st+r) mod 64) i (Z.mod_pos_bound _ 64 ltac:(lia)) I).
 - exact B.
 - rewrite <- A. exact (add6 _ _ _ _ _ (ptr_all i I) origin (low_logic i I)).
Qed.
End Logic.
End StqFastTypeQCursor.
