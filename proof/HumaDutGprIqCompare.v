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
 HumaDutGprIqCount HumaDutGprOpIqTree HumaDutGprOpIqRoute.
Module GprIqCompare.
Import Stq StqWrite StqUpdate GprIqRank.
Definition cmps := [
 [(Pin 223851 123 540);(Pin 223853 161 57);(Pin 223855 161 64);(Pin 223857 161 71);(Pin 223859 161 78);(Pin 223861 161 85);(Pin 223864 161 92);(Pin 223866 161 99)];
 [(Pin 223885 123 541);(Pin 223887 161 58);(Pin 223889 161 65);(Pin 223892 161 72);(Pin 223894 161 79);(Pin 223896 161 86);(Pin 223898 161 93);(Pin 223900 161 100)];
 [(Pin 223920 123 542);(Pin 223922 161 59);(Pin 223924 161 66);(Pin 223926 161 73);(Pin 223928 161 80);(Pin 223930 161 87);(Pin 223933 161 94);(Pin 223935 161 101)];
 [(Pin 223954 123 543);(Pin 223956 161 60);(Pin 223958 161 67);(Pin 223961 161 74);(Pin 223963 161 81);(Pin 223965 161 88);(Pin 223967 161 95);(Pin 223969 161 102)];
 [(Pin 223988 123 544);(Pin 223990 161 61);(Pin 223992 161 68);(Pin 223994 161 75);(Pin 223996 161 82);(Pin 223998 161 89);(Pin 224001 161 96);(Pin 224003 161 103)];
 [(Pin 224022 123 545);(Pin 224024 161 62);(Pin 224026 161 69);(Pin 224029 161 76);(Pin 224031 161 83);(Pin 224033 161 90);(Pin 224035 161 97);(Pin 224037 161 104)];
 [(Pin 224057 123 546);(Pin 224059 161 63);(Pin 224061 161 70);(Pin 224063 161 77);(Pin 224065 161 84);(Pin 224067 161 91);(Pin 224070 161 98);(Pin 224072 161 105)]].
Definition gates := [
 [(Pin 223852 444 24);(Pin 223854 456 883);(Pin 223856 459 64);(Pin 223858 459 124);(Pin 223860 459 184);(Pin 223862 459 244);(Pin 223865 460 17);(Pin 223867 460 77)];
 [(Pin 223886 444 25);(Pin 223888 456 884);(Pin 223891 459 65);(Pin 223893 459 125);(Pin 223895 459 185);(Pin 223897 459 245);(Pin 223899 460 18);(Pin 223901 460 78)];
 [(Pin 223921 444 26);(Pin 223923 456 885);(Pin 223925 459 66);(Pin 223927 459 126);(Pin 223929 459 186);(Pin 223931 459 246);(Pin 223934 460 19);(Pin 223936 460 79)];
 [(Pin 223955 444 27);(Pin 223957 456 886);(Pin 223960 459 67);(Pin 223962 459 127);(Pin 223964 459 187);(Pin 223966 459 247);(Pin 223968 460 20);(Pin 223970 460 80)];
 [(Pin 223989 444 28);(Pin 223991 456 887);(Pin 223993 459 68);(Pin 223995 459 128);(Pin 223997 459 188);(Pin 223999 459 248);(Pin 224002 460 21);(Pin 224004 460 81)];
 [(Pin 224023 444 29);(Pin 224025 456 888);(Pin 224028 459 69);(Pin 224030 459 129);(Pin 224032 459 189);(Pin 224034 459 249);(Pin 224036 460 22);(Pin 224038 460 82)];
 [(Pin 224058 444 30);(Pin 224060 456 889);(Pin 224062 459 70);(Pin 224064 459 130);(Pin 224066 459 190);(Pin 224068 459 250);(Pin 224071 460 23);(Pin 224073 460 83)]].
Definition active := [(Pin 224091 440 592);(Pin 224092 455 275);(Pin 224093 457 6);(Pin 224095 457 32);(Pin 224096 457 58);(Pin 224097 457 84);(Pin 224098 457 110);(Pin 224099 457 136)].
Definition act i:=nth i active zero.
Definition cmp i j:=nth i (nth j cmps []) zero.
Definition out i j:=nth i (nth j gates []) zero.
Definition arg i:=slice (acc i 7) 4 0 3.
Definition expr i j:=match j with O=>VExprUniOp VUniNot (arg i)
 | S _=>VExprBinOp VBinEq (arg i) (RV.lit 3 (Z.of_nat j)) end.
Definition term i j:=VExprBinOp VBinLAnd (ref (act i)) (ref (cmp i j)).
Definition ps:=[123;161;440;444;455;456;457;459;460]%nat.
Definition check f i j :=
 shape_b f (linkof (act i)) 1 && drives_b f (linkof (out i j)) 1 (term i j) &&
 if (j=?0)%nat then true else drives_b f (linkof (cmp i j)) 1 (expr i j).
Lemma all : let f:=WbRobMask.cache ps in
 forallb (fun i=>forallb (check f i) (seq 0 7)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first i : (i<8)%nat -> drives (cmp i 0) 1 (expr i 0).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma validated i j : (i<8)%nat -> (j<7)%nat ->
 at_pin (act i) 1 /\ drives (out i j) 1 (term i j) /\ drives (cmp i j) 1 (expr i j).
Proof.
 intros I J. pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 pose proof (proj1 (forallb_forall _ _) C j (proj2 (in_seq 7 0 j) ltac:(lia))) as D.
 unfold check in D. rewrite !andb_true_iff in D. destruct D as [[A B] E].
 split;[exact (GprPositiveMask.width _ _ _ A)|]. split;[exact (GprPositiveMask.extract _ _ _ _ B)|].
 destruct j;[exact (first _ I)|]. exact (GprPositiveMask.extract ps (linkof (cmp i (S j))) _ (expr i (S j)) E).
Qed.
Lemma unpack st m j : (j<7)%nat ->
 (forall i,(i<8)%nat -> flag_of st (out i j)=Nat.eqb m i) ->
 GprOpIqRoute.owns st m j.
Proof.
 intros J T. split;[exact J|]. do 7 (destruct j;[exact (conj (conj (conj (conj (conj (conj (conj (T O ltac:(lia)) (T 1%nat ltac:(lia))) (T 2%nat ltac:(lia))) (T 3%nat ltac:(lia))) (T 4%nat ltac:(lia))) (T 5%nat ltac:(lia))) (T 6%nat ltac:(lia))) (T 7%nat ltac:(lia)))|]);lia.
Qed.
End GprIqCompare.
