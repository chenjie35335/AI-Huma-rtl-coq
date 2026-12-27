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
Definition spec_rows8:=[Path 24 256583 [(L 211815 2%nat 285%nat);(L 211817 2%nat 495%nat);(L 211819 2%nat 711%nat);(L 211822 2%nat 933%nat);(L 211824 2%nat 1161%nat);(L 211826 2%nat 1395%nat);(L 211828 3%nat 235%nat);(L 211830 3%nat 481%nat)] [(L 211816 534%nat 361%nat);(L 211818 535%nat 27%nat);(L 211820 535%nat 61%nat);(L 211823 535%nat 95%nat);(L 211825 535%nat 129%nat);(L 211827 535%nat 163%nat);(L 211829 535%nat 197%nat);(L 211831 535%nat 231%nat)]
  (L 211832 538%nat 71%nat) (L 211833 539%nat 651%nat) (L 211835 541%nat 29%nat) (L 211836 538%nat 72%nat)
  [(L 211837 551%nat 128%nat);(L 211838 551%nat 129%nat);(L 211840 551%nat 130%nat);(L 211842 551%nat 131%nat);(L 211844 551%nat 132%nat);(L 211846 551%nat 133%nat);(L 211848 551%nat 134%nat);(L 211851 551%nat 135%nat)] [(L 211839 564%nat 1075%nat);(L 211841 568%nat 473%nat);(L 211843 570%nat 590%nat);(L 211845 573%nat 365%nat);(L 211847 575%nat 285%nat);(L 211850 577%nat 486%nat);(L 211852 579%nat 900%nat)] (L 211853 585%nat 126%nat);
Path 25 256584 [(L 211854 2%nat 286%nat);(L 211856 2%nat 496%nat);(L 211858 2%nat 712%nat);(L 211861 2%nat 934%nat);(L 211863 2%nat 1162%nat);(L 211865 2%nat 1396%nat);(L 211867 3%nat 236%nat);(L 211869 3%nat 482%nat)] [(L 211855 534%nat 362%nat);(L 211857 535%nat 28%nat);(L 211860 535%nat 62%nat);(L 211862 535%nat 96%nat);(L 211864 535%nat 130%nat);(L 211866 535%nat 164%nat);(L 211868 535%nat 198%nat);(L 211870 535%nat 232%nat)]
  (L 211873 538%nat 73%nat) (L 211874 539%nat 652%nat) (L 211875 541%nat 30%nat) (L 211876 538%nat 74%nat)
  [(L 211877 551%nat 136%nat);(L 211878 551%nat 137%nat);(L 211880 551%nat 138%nat);(L 211882 551%nat 139%nat);(L 211884 551%nat 140%nat);(L 211886 551%nat 141%nat);(L 211889 551%nat 142%nat);(L 211891 551%nat 143%nat)] [(L 211879 564%nat 1076%nat);(L 211881 568%nat 474%nat);(L 211883 570%nat 591%nat);(L 211885 573%nat 366%nat);(L 211888 575%nat 286%nat);(L 211890 577%nat 487%nat);(L 211892 579%nat 901%nat)] (L 211893 585%nat 127%nat);
Path 26 256585 [(L 211894 2%nat 287%nat);(L 211896 2%nat 497%nat);(L 211899 2%nat 713%nat);(L 211901 2%nat 935%nat);(L 211903 2%nat 1163%nat);(L 211905 2%nat 1397%nat);(L 211907 3%nat 237%nat);(L 211909 3%nat 483%nat)] [(L 211895 534%nat 363%nat);(L 211897 535%nat 29%nat);(L 211900 535%nat 63%nat);(L 211902 535%nat 97%nat);(L 211904 535%nat 131%nat);(L 211906 535%nat 165%nat);(L 211908 535%nat 199%nat);(L 211910 535%nat 233%nat)]
  (L 211911 538%nat 75%nat) (L 211912 539%nat 653%nat) (L 211913 541%nat 31%nat) (L 211914 538%nat 76%nat)
  [(L 211916 551%nat 144%nat);(L 211917 551%nat 145%nat);(L 211919 551%nat 146%nat);(L 211921 551%nat 147%nat);(L 211923 551%nat 148%nat);(L 211925 551%nat 149%nat);(L 211927 551%nat 150%nat);(L 211929 551%nat 151%nat)] [(L 211918 564%nat 1077%nat);(L 211920 568%nat 475%nat);(L 211922 570%nat 592%nat);(L 211924 573%nat 367%nat);(L 211926 575%nat 287%nat);(L 211928 577%nat 488%nat);(L 211930 579%nat 902%nat)] (L 211932 585%nat 128%nat)].
Lemma spec_cert8:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 24 3) spec_rows8).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;551;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
