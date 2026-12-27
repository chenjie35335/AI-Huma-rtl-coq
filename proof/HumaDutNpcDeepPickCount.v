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
Module NpcDeepPickRank.
Import Stq StqWrite SqNextSignals.
Definition sums:=[[(Pin 223295 0 485);(Pin 223296 16 651);(Pin 223297 67 410);(Pin 223298 102 719);(Pin 223299 107 124);(Pin 223300 113 79);(Pin 223301 117 535);(Pin 223302 120 238)];[(Pin 223346 107 186);(Pin 223347 113 117);(Pin 223348 117 571);(Pin 223349 120 288);(Pin 223350 123 595);(Pin 223351 129 49);(Pin 223352 130 483);(Pin 223353 132 747)];[(Pin 223399 107 187);(Pin 223400 113 118);(Pin 223401 117 572);(Pin 223402 120 289);(Pin 223403 123 596);(Pin 223404 129 50);(Pin 223405 130 484);(Pin 223406 132 748)];[(Pin 223450 107 188);(Pin 223451 113 119);(Pin 223452 117 573);(Pin 223453 120 290);(Pin 223454 123 597);(Pin 223455 129 51);(Pin 223456 130 485);(Pin 223457 132 749)];[(Pin 223502 107 189);(Pin 223503 113 120);(Pin 223504 117 574);(Pin 223505 120 291);(Pin 223506 123 598);(Pin 223507 129 52);(Pin 223508 130 486);(Pin 223509 132 750)];[(Pin 223554 107 190);(Pin 223555 113 121);(Pin 223556 117 575);(Pin 223557 120 292);(Pin 223558 123 599);(Pin 223559 129 53);(Pin 223560 130 487);(Pin 223561 132 751)];[(Pin 223606 107 191);(Pin 223607 113 122);(Pin 223608 117 576);(Pin 223609 120 293);(Pin 223610 123 600);(Pin 223611 129 54);(Pin 223612 130 488);(Pin 223613 132 752)];[(Pin 223658 107 192);(Pin 223659 113 123);(Pin 223660 117 577);(Pin 223661 120 294);(Pin 223663 123 601);(Pin 223664 129 55);(Pin 223665 130 489);(Pin 223666 132 753)]].
Definition acts:=[(Pin 223275 102 777);(Pin 223276 103 15);(Pin 223277 103 48);(Pin 223279 103 78);(Pin 223280 103 105);(Pin 223281 103 129);(Pin 223282 103 150);(Pin 223282 103 150)].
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
End NpcDeepPickRank.
