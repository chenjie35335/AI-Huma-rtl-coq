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
From Huma Require Import HumaDutStqFastTypeQPins HumaDutStqFastTypeQHit HumaDutStqFastTypeQRank HumaDutLdOwnerShift.
Module StqFastTypeQOwners.
Import StqFastTypeQPins StqUpdate LdOwnerShift StqFastTypeQRank.
Definition sel i:=nth i [(Pin 220360 130 464);(Pin 220389 160 40);(Pin 220418 160 43);(Pin 220446 160 46);(Pin 220475 160 49);(Pin 220503 160 52);(Pin 220532 160 55);(Pin 220561 160 58)] nilp.
Definition hot i:=nth i [(Pin 220361 123 539);(Pin 220388 134 156);(Pin 220416 134 159);(Pin 220445 134 162);(Pin 220474 134 165);(Pin 220502 134 168);(Pin 220531 134 171);(Pin 220560 134 174)] nilp.
Definition send i:=nth i [(Pin 223706 436 949);(Pin 223729 453 8);(Pin 223748 455 297);(Pin 223767 455 298);(Pin 223786 455 299);(Pin 223807 455 300);(Pin 223826 455 301);(Pin 223847 455 302)] nilp.
Definition gates := [[(Pin 224817 440 597);(Pin 224818 455 280);(Pin 224820 457 11);(Pin 224821 457 37);(Pin 224822 457 63);(Pin 224823 457 89);(Pin 224824 457 115);(Pin 224825 457 141)];
 [(Pin 224860 440 598);(Pin 224861 455 281);(Pin 224862 457 12);(Pin 224863 457 38);(Pin 224864 457 64);(Pin 224865 457 90);(Pin 224866 457 116);(Pin 224868 457 142)];
 [(Pin 224902 440 599);(Pin 224903 455 282);(Pin 224904 457 13);(Pin 224905 457 39);(Pin 224906 457 65);(Pin 224907 457 91);(Pin 224908 457 117);(Pin 224909 457 143)];
 [(Pin 224944 440 600);(Pin 224945 455 283);(Pin 224946 457 14);(Pin 224947 457 40);(Pin 224948 457 66);(Pin 224949 457 92);(Pin 224950 457 118);(Pin 224951 457 144)];
 [(Pin 224985 440 601);(Pin 224986 455 284);(Pin 224988 457 15);(Pin 224989 457 41);(Pin 224990 457 67);(Pin 224991 457 93);(Pin 224992 457 119);(Pin 224993 457 145)];
 [(Pin 225027 440 602);(Pin 225028 455 285);(Pin 225029 457 16);(Pin 225030 457 42);(Pin 225031 457 68);(Pin 225032 457 94);(Pin 225033 457 120);(Pin 225035 457 146)];
 [(Pin 225070 440 603);(Pin 225071 455 286);(Pin 225072 457 17);(Pin 225073 457 43);(Pin 225074 457 69);(Pin 225075 457 95);(Pin 225076 457 121);(Pin 225077 457 147)];
 [(Pin 225112 440 604);(Pin 225113 455 287);(Pin 225114 457 18);(Pin 225115 457 44);(Pin 225116 457 70);(Pin 225117 457 96);(Pin 225118 457 122);(Pin 225119 457 148)]].
Definition owner j i := nth i (nth j gates []) nilp.
Definition gate j i := VExprBinOp VBinLAnd (ref (send i)) (slice (sel i) 8 (Z.of_nat j) 1).
Definition wires f j :=
 check f (StqFastTypeQPins.req j) (VExprUniOp VUniOr (pack8 (owner j))) &&
 forallb (fun i=>check f (owner j i) (gate j i)) (seq 0 8).
Definition pgset := [440;455;457;460]%nat.
Lemma all_ok : (let f:=WbRobMask.cache pgset in forallb (wires f) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ok p e: check (WbRobMask.cache pgset) p e=true -> drives p 1 e.
Proof. intro C. apply StqFastTypeQPins.checked in C. unfold route_eq in C. rewrite WbRobMask.cache_ok in C. exact C. Qed.
Lemma certified j : (j<8)%nat ->
 drives (StqFastTypeQPins.req j) 1 (VExprUniOp VUniOr (pack8 (owner j))) /\
 forall i, (i<8)%nat -> drives (owner j i) 1 (gate j i).
Proof.
 intro I. pose proof all_ok as V. cbv zeta in V. apply forallb_forall with (x:=j) in V;[|apply in_seq;lia].
 apply andb_true_iff in V as [A B]. split;[exact (ok _ _ A)|]. intros i L.
 apply forallb_forall with (x:=i) in B;[exact (ok _ _ B)|apply in_seq;lia].
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma power i p : (i<8)%nat -> drives p 8 (sh (slice (acc i 7) 4 0 3)) ->
 good d st 8 (ref p) (2^(rank st i)).
Proof.
 intros I T. destruct (StqFastTypeQRank.valid i 7 I ltac:(lia)) as [_ D].
 assert (K:member (row_at cells) (acc i 7) 4).
 { unfold member. unfold drives in D. cbv zeta in D. rewrite D. split;reflexivity. }
 destruct (fragment d st H _ 4 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K) as [_ V].
 assert (R:0<=rank st i<8) by (unfold rank;pose proof (RobTally.range (req st) i);lia).
 unfold grab in V. rewrite (Stq.result d st H _ _ _ _ D (proj2 (total d st H i I))),
    cut_zero,(Z.mod_small (rank st i) (2^3) R) in V by lia.
 split;[split;[apply Z.pow_nonneg;lia|apply Z.pow_lt_mono_r;lia]|].
 exact (compute d st H _ _ _ _ _ _ T (LdOwnerShift.shifted d st _ _ R V)).
Qed.
End Run.
End StqFastTypeQOwners.
