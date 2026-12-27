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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepIqTree HumaDutNpcDeepIqRoute.
Module NpcDeepPickCompare.
Import Stq StqWrite StqUpdate NpcDeepPickRank.
Definition cmps:=[[(Pin 224628 123 561);(Pin 224630 134 56);(Pin 224632 134 61);(Pin 224634 134 66);(Pin 224636 134 71);(Pin 224638 134 76);(Pin 224640 134 81);(Pin 224643 134 86)];[(Pin 224663 123 562);(Pin 224665 134 57);(Pin 224667 134 62);(Pin 224669 134 67);(Pin 224671 134 72);(Pin 224673 134 77);(Pin 224675 134 82);(Pin 224678 134 87)];[(Pin 224697 123 563);(Pin 224699 134 58);(Pin 224701 134 63);(Pin 224704 134 68);(Pin 224706 134 73);(Pin 224708 134 78);(Pin 224710 134 83);(Pin 224712 134 88)];[(Pin 224732 123 564);(Pin 224734 134 59);(Pin 224736 134 64);(Pin 224738 134 69);(Pin 224740 134 74);(Pin 224742 134 79);(Pin 224744 134 84);(Pin 224747 134 89)];[(Pin 224766 123 565);(Pin 224768 134 60);(Pin 224770 134 65);(Pin 224773 134 70);(Pin 224775 134 75);(Pin 224777 134 80);(Pin 224779 134 85);(Pin 224781 134 90)]].
Definition gates:=[[(Pin 224629 444 45);(Pin 224631 456 904);(Pin 224633 459 85);(Pin 224635 459 145);(Pin 224637 459 205);(Pin 224639 459 265);(Pin 224642 460 38);(Pin 224644 460 98)];[(Pin 224664 444 46);(Pin 224666 456 905);(Pin 224668 459 86);(Pin 224670 459 146);(Pin 224672 459 206);(Pin 224674 459 266);(Pin 224677 460 39);(Pin 224679 460 99)];[(Pin 224698 444 47);(Pin 224700 456 906);(Pin 224702 459 87);(Pin 224705 459 147);(Pin 224707 459 207);(Pin 224709 459 267);(Pin 224711 460 40);(Pin 224713 460 100)];[(Pin 224733 444 48);(Pin 224735 456 907);(Pin 224737 459 88);(Pin 224739 459 148);(Pin 224741 459 208);(Pin 224743 459 268);(Pin 224746 460 41);(Pin 224748 460 101)];[(Pin 224767 444 49);(Pin 224769 456 908);(Pin 224771 459 89);(Pin 224774 459 149);(Pin 224776 459 209);(Pin 224778 459 269);(Pin 224780 460 42);(Pin 224782 460 102)]].
Definition active:=[(Pin 224807 440 596);(Pin 224808 455 279);(Pin 224809 457 10);(Pin 224810 457 36);(Pin 224811 457 62);(Pin 224812 457 88);(Pin 224813 457 114);(Pin 224815 457 140)].
Definition act i:=nth i active zero.
Definition cmp i j:=nth i (nth j cmps []) zero.
Definition out i j:=nth i (nth j gates []) zero.
Definition arg i:=slice (acc i 7) 4 0 3.
Definition expr i j:=match j with O=>VExprUniOp VUniNot (arg i)
 | S _=>VExprBinOp VBinEq (arg i) (RV.lit 3 (Z.of_nat j)) end.
Definition term i j:=VExprBinOp VBinLAnd (ref (act i)) (ref (cmp i j)).
Definition ps:=[123;134;440;444;455;456;457;459;460]%nat.
Definition check f i j :=
 shape_b f (linkof (act i)) 1 && drives_b f (linkof (out i j)) 1 (term i j) &&
 if (j=?0)%nat then true else drives_b f (linkof (cmp i j)) 1 (expr i j).
Lemma all : let f:=WbRobMask.cache ps in
 forallb (fun i=>forallb (check f i) (seq 0 5)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first i : (i<8)%nat -> drives (cmp i 0) 1 (expr i 0).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma validated i j : (i<8)%nat -> (j<5)%nat ->
 at_pin (act i) 1 /\ drives (out i j) 1 (term i j) /\ drives (cmp i j) 1 (expr i j).
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 pose proof (proj1 (forallb_forall _ _) C j (proj2 (in_seq 5 0 j) ltac:(lia))) as D.
 unfold check in D. rewrite !andb_true_iff in D. destruct D as [[A B] E].
 split;[exact (GprPositiveMask.width _ _ _ A)|]. split;[exact (GprPositiveMask.extract _ _ _ _ B)|].
 destruct j;[exact (first _ I)|]. exact (GprPositiveMask.extract ps (linkof (cmp i (S j))) _ (expr i (S j)) E).
Qed.
Lemma unpack st m j : (j<5)%nat ->
 (forall i,(i<8)%nat -> flag_of st (out i j)=Nat.eqb m i) ->
 NpcDeepIqRoute.owns st m j.
Proof.
 intros J T. split;[exact J|]. do 5 (destruct j;[exact (conj (conj (conj (conj (conj (conj (conj (T O ltac:(lia)) (T 1%nat ltac:(lia))) (T 2%nat ltac:(lia))) (T 3%nat ltac:(lia))) (T 4%nat ltac:(lia))) (T 5%nat ltac:(lia))) (T 6%nat ltac:(lia))) (T 7%nat ltac:(lia)))|]);lia.
Qed.
End NpcDeepPickCompare.
