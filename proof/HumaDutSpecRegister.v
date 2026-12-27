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
From Huma Require Import HumaDutSpecSnapshot.
From Huma Require Import HumaDutMoveSample HumaDutMatchDecodeBus HumaDutMatchFtqLogic.
Module SpecRegister.
Import SpecSnapshot.
Record pins:=Pins{din:link;inner:link;write:link;enable:link;payload:link;unused:Z}.
Definition rows:=[Pins (L 278698 649%nat 181%nat) (L 278697 648%nat 72%nat) (L 278695 643%nat 740%nat) (L 218537 535%nat 241%nat) (L 218552 642%nat 821%nat) 367026;
Pins (L 278669 649%nat 182%nat) (L 278668 648%nat 73%nat) (L 278667 643%nat 741%nat) (L 218573 535%nat 243%nat) (L 218588 642%nat 822%nat) 367023;
Pins (L 278618 649%nat 183%nat) (L 278617 648%nat 74%nat) (L 278616 643%nat 742%nat) (L 218609 535%nat 245%nat) (L 218625 642%nat 823%nat) 367014;
Pins (L 278584 649%nat 184%nat) (L 278583 648%nat 75%nat) (L 278582 643%nat 743%nat) (L 218646 535%nat 247%nat) (L 218661 642%nat 824%nat) 367004;
Pins (L 278537 649%nat 185%nat) (L 278536 648%nat 76%nat) (L 278535 643%nat 744%nat) (L 218683 535%nat 249%nat) (L 218698 642%nat 825%nat) 366992;
Pins (L 278500 649%nat 186%nat) (L 278499 648%nat 77%nat) (L 278498 643%nat 745%nat) (L 218719 535%nat 251%nat) (L 218734 642%nat 826%nat) 366988;
Pins (L 277777 649%nat 187%nat) (L 277776 648%nat 78%nat) (L 277775 643%nat 746%nat) (L 218755 535%nat 253%nat) (L 218770 642%nat 827%nat) 366655;
Pins (L 277747 649%nat 188%nat) (L 277746 648%nat 79%nat) (L 277745 643%nat 747%nat) (L 218791 535%nat 255%nat) (L 218806 642%nat 828%nat) 366652;
Pins (L 277713 649%nat 189%nat) (L 277711 648%nat 80%nat) (L 277710 643%nat 748%nat) (L 218827 535%nat 257%nat) (L 218842 642%nat 829%nat) 366648;
Pins (L 277695 649%nat 190%nat) (L 277694 648%nat 81%nat) (L 277693 643%nat 749%nat) (L 218863 535%nat 259%nat) (L 218878 642%nat 830%nat) 366643;
Pins (L 277667 649%nat 191%nat) (L 277666 648%nat 82%nat) (L 277665 643%nat 750%nat) (L 218899 535%nat 261%nat) (L 218914 642%nat 831%nat) 366639;
Pins (L 277630 649%nat 192%nat) (L 277629 648%nat 83%nat) (L 277627 643%nat 751%nat) (L 218935 535%nat 263%nat) (L 218950 642%nat 832%nat) 366635;
Pins (L 277612 649%nat 193%nat) (L 277611 648%nat 84%nat) (L 277610 643%nat 752%nat) (L 218971 535%nat 265%nat) (L 218986 642%nat 833%nat) 366631;
Pins (L 277584 649%nat 194%nat) (L 277582 648%nat 85%nat) (L 277581 643%nat 753%nat) (L 219007 535%nat 267%nat) (L 219022 642%nat 834%nat) 366627;
Pins (L 277551 649%nat 195%nat) (L 277550 648%nat 86%nat) (L 277549 643%nat 754%nat) (L 219043 535%nat 269%nat) (L 219058 642%nat 835%nat) 366623;
Pins (L 277532 649%nat 196%nat) (L 277531 648%nat 87%nat) (L 277530 643%nat 755%nat) (L 219080 535%nat 271%nat) (L 219095 642%nat 836%nat) 366618;
Pins (L 277504 649%nat 197%nat) (L 277503 648%nat 88%nat) (L 277501 643%nat 756%nat) (L 219117 535%nat 273%nat) (L 219132 642%nat 837%nat) 366613;
Pins (L 277472 649%nat 198%nat) (L 277471 648%nat 89%nat) (L 277470 643%nat 757%nat) (L 219154 535%nat 275%nat) (L 219172 642%nat 838%nat) 366610;
Pins (L 277432 649%nat 199%nat) (L 277431 648%nat 90%nat) (L 277430 643%nat 758%nat) (L 219198 535%nat 277%nat) (L 219215 642%nat 839%nat) 366597;
Pins (L 277403 649%nat 200%nat) (L 277402 648%nat 91%nat) (L 277400 643%nat 759%nat) (L 219241 535%nat 279%nat) (L 219258 642%nat 840%nat) 366592;
Pins (L 277368 649%nat 201%nat) (L 277367 648%nat 92%nat) (L 277364 643%nat 760%nat) (L 219283 535%nat 281%nat) (L 219300 642%nat 841%nat) 366586;
Pins (L 277347 649%nat 202%nat) (L 277346 648%nat 93%nat) (L 277345 643%nat 761%nat) (L 219326 535%nat 283%nat) (L 219342 642%nat 842%nat) 366579;
Pins (L 277318 649%nat 203%nat) (L 277317 648%nat 94%nat) (L 277316 643%nat 762%nat) (L 219367 535%nat 285%nat) (L 219386 642%nat 843%nat) 366574;
Pins (L 277278 649%nat 204%nat) (L 277277 648%nat 95%nat) (L 277276 643%nat 763%nat) (L 219411 535%nat 287%nat) (L 219428 642%nat 844%nat) 366566;
Pins (L 277258 649%nat 205%nat) (L 277257 648%nat 96%nat) (L 277256 643%nat 764%nat) (L 219455 535%nat 289%nat) (L 219472 642%nat 845%nat) 366559;
Pins (L 277229 649%nat 206%nat) (L 277228 648%nat 97%nat) (L 277227 643%nat 765%nat) (L 219497 535%nat 291%nat) (L 219514 642%nat 846%nat) 366554;
Pins (L 277195 649%nat 207%nat) (L 277194 648%nat 98%nat) (L 277193 643%nat 766%nat) (L 219539 535%nat 293%nat) (L 219556 642%nat 847%nat) 366549;
Pins (L 277176 649%nat 208%nat) (L 277175 648%nat 99%nat) (L 277174 643%nat 767%nat) (L 219581 535%nat 295%nat) (L 219599 642%nat 848%nat) 366543;
Pins (L 277147 649%nat 209%nat) (L 277146 648%nat 100%nat) (L 277145 643%nat 768%nat) (L 219624 535%nat 297%nat) (L 219642 642%nat 849%nat) 366538;
Pins (L 277113 649%nat 210%nat) (L 277112 648%nat 101%nat) (L 277111 643%nat 769%nat) (L 219668 535%nat 299%nat) (L 219685 642%nat 850%nat) 366533;
Pins (L 277098 649%nat 211%nat) (L 277097 648%nat 102%nat) (L 277096 643%nat 770%nat) (L 219711 535%nat 301%nat) (L 219728 642%nat 851%nat) 366529;
Pins (L 277071 649%nat 212%nat) (L 277070 648%nat 103%nat) (L 277069 643%nat 771%nat) (L 219753 535%nat 303%nat) (L 219770 642%nat 852%nat) 366525].
Definition row i:=nth i rows (hd (Pins addr addr addr addr addr 0) rows).
Definition pin l:=MoveSample.pin l 238.
Definition wired i :=
 let z:=row i in
 Capture.ff 238 (pin (slot i)) (pin (din z)) /\
 drives (din z) 238 (VExprCond (node 2) (op (inner z)) (RV.lit 238 0)) /\
 drives (inner z) 238 (VExprCond (node 2) (op (write z)) (node (unused z))) /\
 drives (write z) 238 (VExprCond (op (enable z)) (op (payload z)) (op (slot i))) /\
 atwidth (enable z) 1 /\ atwidth (payload z) 238 /\ atwidth (slot i) 238.
End SpecRegister.
