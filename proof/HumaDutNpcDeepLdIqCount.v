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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqWrite HumaDutSqNextSignals HumaDutRobDoneTally.
Module NpcDeepLdIqRank.
Import Stq StqWrite SqNextSignals.
Definition sums:=[[(Pin 223295 0 485);(Pin 223296 16 651);(Pin 223297 67 410);(Pin 223298 102 719);(Pin 223299 107 124);(Pin 223300 113 79);(Pin 223301 117 535);(Pin 223302 120 238)];[(Pin 223318 107 204);(Pin 223319 113 133);(Pin 223320 117 589);(Pin 223321 120 310);(Pin 223322 123 617);(Pin 223323 129 71);(Pin 223324 130 505);(Pin 223325 132 769)];[(Pin 223369 107 205);(Pin 223370 113 134);(Pin 223371 117 590);(Pin 223372 120 311);(Pin 223373 123 618);(Pin 223374 129 72);(Pin 223375 130 506);(Pin 223377 132 770)];[(Pin 223420 107 206);(Pin 223421 113 135);(Pin 223422 117 591);(Pin 223423 120 312);(Pin 223424 123 619);(Pin 223425 129 73);(Pin 223426 130 507);(Pin 223427 132 771)];[(Pin 223473 107 207);(Pin 223474 113 136);(Pin 223475 117 592);(Pin 223476 120 313);(Pin 223477 123 620);(Pin 223478 129 74);(Pin 223479 130 508);(Pin 223481 132 772)];[(Pin 223524 107 208);(Pin 223525 113 137);(Pin 223526 117 593);(Pin 223527 120 314);(Pin 223528 123 621);(Pin 223529 129 75);(Pin 223530 130 509);(Pin 223531 132 773)];[(Pin 223576 107 209);(Pin 223577 113 138);(Pin 223578 117 594);(Pin 223579 120 315);(Pin 223580 123 622);(Pin 223581 129 76);(Pin 223582 130 510);(Pin 223584 132 774)];[(Pin 223629 107 210);(Pin 223630 113 139);(Pin 223631 117 595);(Pin 223632 120 316);(Pin 223633 123 623);(Pin 223634 129 77);(Pin 223635 130 511);(Pin 223636 132 775)]].
Definition acts:=[(Pin 223252 102 783);(Pin 223253 103 21);(Pin 223254 103 54);(Pin 223255 103 84);(Pin 223256 103 111);(Pin 223257 103 135);(Pin 223258 103 156);(Pin 223258 103 156)].
Definition zero := Pin 0 0 0.
Definition source j := nth j acts zero.
Definition acc i j := nth j (nth i sums []) zero.
Definition add i j :=
 let p := source j in let r := acc i j in
 let a := match j with O => RV.lit 4 0 | S h => ref (acc i h) end in
 let x := if (j <? i)%nat then RobTally.send1 (id p) else RV.lit 4 0 in
 at_pin p 1 /\ drives r 4 (VExprBinOp VBinAdd a x).
Definition linkof p:=L (id p) (pg p) (ix p).
Definition verified f i j :=
 let p := source j in let r := acc i j in
 let a := match j with O => RV.lit 4 0 | S h => ref (acc i h) end in
 let x := if (j <? i)%nat then RobTally.send1 (id p) else RV.lit 4 0 in
 shape_b f (linkof p) 1 && drives_b f (linkof r) 4 (VExprBinOp VBinAdd a x).
Definition ps:=[0;16;67;102;103;107;113;117;120;123;129;130;132]%nat.
Lemma checked : let f:=WbRobMask.cache ps in
 forallb (fun i=>forallb (verified f i) (seq 0 8)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Definition req st j := flag_of st (source j).
Definition rank st i := RobTally.tally (req st) i.
Definition prefix st i j := rank st (Nat.min i j).
Definition term st i j := if (j <? i)%nat then req st j else false.
Lemma following st i j : prefix st i (S j) = prefix st i j + Z.b2z (term st i j).
Proof.
 unfold prefix,rank,term. destruct (j <? i)%nat eqn:L.
 - apply Nat.ltb_lt in L. rewrite !Nat.min_r by lia. reflexivity.
 - apply Nat.ltb_ge in L. rewrite !Nat.min_l by lia. now rewrite Z.add_0_r.
Qed.
Lemma valid i j : (i<8)%nat -> (j<8)%nat -> add i j.
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 pose proof (proj1 (forallb_forall _ _) C j (proj2 (in_seq 8 0 j) ltac:(lia))) as D.
 unfold verified in D. apply andb_true_iff in D as [A B].
 exact (conj (GprPositiveMask.width _ _ _ A) (GprPositiveMask.extract _ _ _ _ B)).
Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma component i j : at_pin (source j) 1 ->
 G 4 (if (j <? i)%nat then RobTally.send1 (id (source j)) else RV.lit 4 0)
 (Z.b2z (term st i j)).
Proof.
 intro T. unfold term. destruct (j <? i)%nat;[|split;[cbn;lia|reflexivity]].
 pose proof (StqWrite.flagbit _ _ H _ T) as X. unfold req.
 split;[destruct (flag_of _ _);cbn;lia|].
 unfold ev,RobTally.send1,join,node,RV.cast. cbn [evalExpr].
 unfold PhysicalGuard.read in X. rewrite X. destruct (flag_of st _);reflexivity.
Qed.
Lemma pair a b x y : G 4 a x -> G 4 b y -> ev d st (VExprBinOp VBinAdd a b) = value 4 (x+y).
Proof.
 intros [X A] [Y B]. unfold ev. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
 change (Sret (HMapBits (szBAdd (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (x+y)).
 unfold szBAdd,szBin,szNorm,szNormZ. cbn [zof szof snof].
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
Qed.
Lemma count i j : (i<8)%nat -> (j<8)%nat ->
 G 4 (ref (acc i j)) (prefix st i (S j)).
Proof.
 intros I. induction j as [j IH] using lt_wf_ind. intro J.
 destruct (valid i j I J) as [T R].
 assert (A:G 4 (match j with O=>RV.lit 4 0|S k=>ref (acc i k) end) (prefix st i j)).
 { destruct j;[unfold prefix,rank;rewrite Nat.min_0_r;split;[cbn;lia|reflexivity]|apply IH;lia]. }
 assert (C:0<=prefix st i (S j)<2^4).
 { unfold prefix,rank. pose proof (RobTally.range (req st) (Nat.min i (S j))). lia. }
 split;[exact C|]. apply (compute _ _ H _ _ _ _ _ _ R).
 apply resize_same;[lia|exact C|]. rewrite following. exact (pair _ _ _ _ A (component i j T)).
Qed.
Lemma total i : (i<8)%nat -> G 4 (ref (acc i 7)) (rank st i).
Proof.
 intro I. pose proof (count i 7 I ltac:(lia)) as C. unfold prefix in C.
 now rewrite Nat.min_l in C by lia.
Qed.
End Run.
End NpcDeepLdIqRank.
