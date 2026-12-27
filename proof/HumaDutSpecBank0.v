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
Definition spec_rows0:=[Path 0 256567 [(L 210878 2%nat 261%nat);(L 210880 2%nat 471%nat);(L 210882 2%nat 687%nat);(L 210885 2%nat 909%nat);(L 210887 2%nat 1137%nat);(L 210889 2%nat 1371%nat);(L 210891 3%nat 211%nat);(L 210893 3%nat 457%nat)] [(L 210879 534%nat 337%nat);(L 210881 535%nat 3%nat);(L 210884 535%nat 37%nat);(L 210886 535%nat 71%nat);(L 210888 535%nat 105%nat);(L 210890 535%nat 139%nat);(L 210892 535%nat 173%nat);(L 210894 535%nat 207%nat)]
  (L 210896 538%nat 23%nat) (L 210897 539%nat 627%nat) (L 210898 541%nat 5%nat) (L 210899 538%nat 24%nat)
  [(L 210900 550%nat 206%nat);(L 210901 550%nat 207%nat);(L 210903 550%nat 208%nat);(L 210905 550%nat 209%nat);(L 210907 550%nat 210%nat);(L 210909 550%nat 211%nat);(L 210911 550%nat 212%nat);(L 210913 550%nat 213%nat)] [(L 210902 564%nat 1051%nat);(L 210904 568%nat 449%nat);(L 210906 570%nat 566%nat);(L 210908 573%nat 341%nat);(L 210910 575%nat 261%nat);(L 210912 577%nat 462%nat);(L 210914 579%nat 876%nat)] (L 210916 585%nat 102%nat);
Path 1 256578 [(L 210917 2%nat 262%nat);(L 210919 2%nat 472%nat);(L 210921 2%nat 688%nat);(L 210923 2%nat 910%nat);(L 210925 2%nat 1138%nat);(L 210927 2%nat 1372%nat);(L 210929 3%nat 212%nat);(L 210931 3%nat 458%nat)] [(L 210918 534%nat 338%nat);(L 210920 535%nat 4%nat);(L 210922 535%nat 38%nat);(L 210924 535%nat 72%nat);(L 210926 535%nat 106%nat);(L 210928 535%nat 140%nat);(L 210930 535%nat 174%nat);(L 210932 535%nat 208%nat)]
  (L 210934 538%nat 25%nat) (L 210935 539%nat 628%nat) (L 210936 541%nat 6%nat) (L 210937 538%nat 26%nat)
  [(L 210938 550%nat 214%nat);(L 210939 550%nat 215%nat);(L 210941 550%nat 216%nat);(L 210943 550%nat 217%nat);(L 210945 550%nat 218%nat);(L 210948 550%nat 219%nat);(L 210950 550%nat 220%nat);(L 210952 550%nat 221%nat)] [(L 210940 564%nat 1052%nat);(L 210942 568%nat 450%nat);(L 210944 570%nat 567%nat);(L 210947 573%nat 342%nat);(L 210949 575%nat 262%nat);(L 210951 577%nat 463%nat);(L 210953 579%nat 877%nat)] (L 210954 585%nat 103%nat);
Path 2 256589 [(L 210955 2%nat 263%nat);(L 210958 2%nat 473%nat);(L 210960 2%nat 689%nat);(L 210962 2%nat 911%nat);(L 210964 2%nat 1139%nat);(L 210966 2%nat 1373%nat);(L 210968 3%nat 213%nat);(L 210970 3%nat 459%nat)] [(L 210956 534%nat 339%nat);(L 210959 535%nat 5%nat);(L 210961 535%nat 39%nat);(L 210963 535%nat 73%nat);(L 210965 535%nat 107%nat);(L 210967 535%nat 141%nat);(L 210969 535%nat 175%nat);(L 210971 535%nat 209%nat)]
  (L 210973 538%nat 27%nat) (L 210974 539%nat 629%nat) (L 210975 541%nat 7%nat) (L 210976 538%nat 28%nat)
  [(L 210977 550%nat 222%nat);(L 210978 550%nat 223%nat);(L 210980 550%nat 224%nat);(L 210982 550%nat 225%nat);(L 210985 550%nat 226%nat);(L 210987 550%nat 227%nat);(L 210989 550%nat 228%nat);(L 210991 550%nat 229%nat)] [(L 210979 564%nat 1053%nat);(L 210981 568%nat 451%nat);(L 210984 570%nat 568%nat);(L 210986 573%nat 343%nat);(L 210988 575%nat 263%nat);(L 210990 577%nat 464%nat);(L 210992 579%nat 878%nat)] (L 210993 585%nat 104%nat)].
Lemma spec_cert0:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 0 3) spec_rows0).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;550;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
