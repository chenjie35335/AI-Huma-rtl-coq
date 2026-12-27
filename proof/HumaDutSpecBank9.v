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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap HumaDutSpecCache.
Import StateNextMap.
Definition spec_rows9:=[Path 27 256586 [(L 211933 2%nat 288%nat);(L 211936 2%nat 498%nat);(L 211938 2%nat 714%nat);(L 211940 2%nat 936%nat);(L 211942 2%nat 1164%nat);(L 211945 2%nat 1398%nat);(L 211947 3%nat 238%nat);(L 211949 3%nat 484%nat)] [(L 211934 534%nat 364%nat);(L 211937 535%nat 30%nat);(L 211939 535%nat 64%nat);(L 211941 535%nat 98%nat);(L 211944 535%nat 132%nat);(L 211946 535%nat 166%nat);(L 211948 535%nat 200%nat);(L 211950 535%nat 234%nat)]
  (L 211951 538%nat 77%nat) (L 211952 539%nat 654%nat) (L 211953 541%nat 32%nat) (L 211954 538%nat 78%nat)
  [(L 211956 551%nat 152%nat);(L 211957 551%nat 153%nat);(L 211959 551%nat 154%nat);(L 211961 551%nat 155%nat);(L 211963 551%nat 156%nat);(L 211965 551%nat 157%nat);(L 211967 551%nat 158%nat);(L 211969 551%nat 159%nat)] [(L 211958 564%nat 1078%nat);(L 211960 568%nat 476%nat);(L 211962 570%nat 593%nat);(L 211964 573%nat 368%nat);(L 211966 575%nat 288%nat);(L 211968 577%nat 489%nat);(L 211970 579%nat 903%nat)] (L 211972 585%nat 129%nat);
Path 28 256587 [(L 211973 2%nat 289%nat);(L 211975 2%nat 499%nat);(L 211977 2%nat 715%nat);(L 211979 2%nat 937%nat);(L 211982 2%nat 1165%nat);(L 211984 2%nat 1399%nat);(L 211986 3%nat 239%nat);(L 211988 3%nat 485%nat)] [(L 211974 534%nat 365%nat);(L 211976 535%nat 31%nat);(L 211978 535%nat 65%nat);(L 211980 535%nat 99%nat);(L 211983 535%nat 133%nat);(L 211985 535%nat 167%nat);(L 211987 535%nat 201%nat);(L 211989 535%nat 235%nat)]
  (L 211990 538%nat 79%nat) (L 211991 539%nat 655%nat) (L 211992 541%nat 33%nat) (L 211993 538%nat 80%nat)
  [(L 211995 551%nat 160%nat);(L 211996 551%nat 161%nat);(L 211998 551%nat 162%nat);(L 212000 551%nat 163%nat);(L 212002 551%nat 164%nat);(L 212004 551%nat 165%nat);(L 212006 551%nat 166%nat);(L 212008 551%nat 167%nat)] [(L 211997 564%nat 1079%nat);(L 211999 568%nat 477%nat);(L 212001 570%nat 594%nat);(L 212003 573%nat 369%nat);(L 212005 575%nat 289%nat);(L 212007 577%nat 490%nat);(L 212010 579%nat 904%nat)] (L 212011 585%nat 130%nat);
Path 29 256588 [(L 212012 2%nat 290%nat);(L 212014 2%nat 500%nat);(L 212016 2%nat 716%nat);(L 212019 2%nat 938%nat);(L 212021 2%nat 1166%nat);(L 212023 3%nat 0%nat);(L 212025 3%nat 240%nat);(L 212027 3%nat 486%nat)] [(L 212013 534%nat 366%nat);(L 212015 535%nat 32%nat);(L 212017 535%nat 66%nat);(L 212020 535%nat 100%nat);(L 212022 535%nat 134%nat);(L 212024 535%nat 168%nat);(L 212026 535%nat 202%nat);(L 212028 535%nat 236%nat)]
  (L 212029 538%nat 81%nat) (L 212030 539%nat 656%nat) (L 212032 541%nat 34%nat) (L 212033 538%nat 82%nat)
  [(L 212034 551%nat 168%nat);(L 212035 551%nat 169%nat);(L 212037 551%nat 170%nat);(L 212039 551%nat 171%nat);(L 212041 551%nat 172%nat);(L 212043 551%nat 173%nat);(L 212045 551%nat 174%nat);(L 212048 551%nat 175%nat)] [(L 212036 564%nat 1080%nat);(L 212038 568%nat 478%nat);(L 212040 570%nat 595%nat);(L 212042 573%nat 370%nat);(L 212044 575%nat 290%nat);(L 212047 577%nat 491%nat);(L 212049 579%nat 905%nat)] (L 212050 585%nat 131%nat)].
Lemma spec_cert9:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 27 3) spec_rows9).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
