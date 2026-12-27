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
Definition spec_rows1:=[Path 3 256593 [(L 210994 2%nat 264%nat);(L 210997 2%nat 474%nat);(L 210999 2%nat 690%nat);(L 211001 2%nat 912%nat);(L 211003 2%nat 1140%nat);(L 211005 2%nat 1374%nat);(L 211007 3%nat 214%nat);(L 211010 3%nat 460%nat)] [(L 210996 534%nat 340%nat);(L 210998 535%nat 6%nat);(L 211000 535%nat 40%nat);(L 211002 535%nat 74%nat);(L 211004 535%nat 108%nat);(L 211006 535%nat 142%nat);(L 211008 535%nat 176%nat);(L 211011 535%nat 210%nat)]
  (L 211012 538%nat 29%nat) (L 211013 539%nat 630%nat) (L 211014 541%nat 8%nat) (L 211015 538%nat 30%nat)
  [(L 211016 550%nat 230%nat);(L 211017 550%nat 231%nat);(L 211019 550%nat 232%nat);(L 211022 550%nat 233%nat);(L 211024 550%nat 234%nat);(L 211026 550%nat 235%nat);(L 211028 550%nat 236%nat);(L 211030 550%nat 237%nat)] [(L 211018 564%nat 1054%nat);(L 211021 568%nat 452%nat);(L 211023 570%nat 569%nat);(L 211025 573%nat 344%nat);(L 211027 575%nat 264%nat);(L 211029 577%nat 465%nat);(L 211031 579%nat 879%nat)] (L 211032 585%nat 105%nat);
Path 4 256594 [(L 211034 2%nat 265%nat);(L 211036 2%nat 475%nat);(L 211038 2%nat 691%nat);(L 211040 2%nat 913%nat);(L 211042 2%nat 1141%nat);(L 211044 2%nat 1375%nat);(L 211046 3%nat 215%nat);(L 211049 3%nat 461%nat)] [(L 211035 534%nat 341%nat);(L 211037 535%nat 7%nat);(L 211039 535%nat 41%nat);(L 211041 535%nat 75%nat);(L 211043 535%nat 109%nat);(L 211045 535%nat 143%nat);(L 211048 535%nat 177%nat);(L 211050 535%nat 211%nat)]
  (L 211051 538%nat 31%nat) (L 211052 539%nat 631%nat) (L 211054 541%nat 9%nat) (L 211055 538%nat 32%nat)
  [(L 211056 550%nat 238%nat);(L 211057 550%nat 239%nat);(L 211060 550%nat 240%nat);(L 211062 550%nat 241%nat);(L 211064 550%nat 242%nat);(L 211066 550%nat 243%nat);(L 211068 550%nat 244%nat);(L 211070 550%nat 245%nat)] [(L 211059 564%nat 1055%nat);(L 211061 568%nat 453%nat);(L 211063 570%nat 570%nat);(L 211065 573%nat 345%nat);(L 211067 575%nat 265%nat);(L 211069 577%nat 466%nat);(L 211071 579%nat 880%nat)] (L 211073 585%nat 106%nat);
Path 5 256595 [(L 211074 2%nat 266%nat);(L 211076 2%nat 476%nat);(L 211078 2%nat 692%nat);(L 211080 2%nat 914%nat);(L 211082 2%nat 1142%nat);(L 211084 2%nat 1376%nat);(L 211086 3%nat 216%nat);(L 211088 3%nat 462%nat)] [(L 211075 534%nat 342%nat);(L 211077 535%nat 8%nat);(L 211079 535%nat 42%nat);(L 211081 535%nat 76%nat);(L 211083 535%nat 110%nat);(L 211085 535%nat 144%nat);(L 211087 535%nat 178%nat);(L 211089 535%nat 212%nat)]
  (L 211090 538%nat 33%nat) (L 211091 539%nat 632%nat) (L 211092 541%nat 10%nat) (L 211093 538%nat 34%nat)
  [(L 211094 550%nat 246%nat);(L 211096 550%nat 247%nat);(L 211098 550%nat 248%nat);(L 211100 550%nat 249%nat);(L 211102 550%nat 250%nat);(L 211104 550%nat 251%nat);(L 211106 550%nat 252%nat);(L 211108 550%nat 253%nat)] [(L 211097 564%nat 1056%nat);(L 211099 568%nat 454%nat);(L 211101 570%nat 571%nat);(L 211103 573%nat 346%nat);(L 211105 575%nat 266%nat);(L 211107 577%nat 467%nat);(L 211109 579%nat 881%nat)] (L 211110 585%nat 107%nat)].
Lemma spec_cert1:Forall (fun p=>SpecMap.trace (fst p) (snd p)) (combine (seq 3 3) spec_rows1).
Proof. apply (SpecCache.rows [2;3;534;535;538;539;541;550;564;568;570;573;575;577;579;585]%nat). do 3 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
