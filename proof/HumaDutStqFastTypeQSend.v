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
From Huma Require Import HumaDutLdOwnerClass HumaDutStqFastTypeQHit HumaDutRobDoneOffers.
Module StqFastTypeQSend.
Import RobTally.
Definition sendp i:=nth i [(Pin 223706 436 949);(Pin 223729 453 8);(Pin 223748 455 297);(Pin 223767 455 298);(Pin 223786 455 299);(Pin 223807 455 300);(Pin 223826 455 301);(Pin 223847 455 302)] (Pin 0 0 0).
Definition first i:=nth i [(Pin 223700 419 91);(Pin 223715 419 92);(Pin 223734 419 93);(Pin 223753 419 94);(Pin 223773 419 95);(Pin 223792 419 96);(Pin 223812 419 97);(Pin 223832 419 98)] (Pin 0 0 0).
Definition lsu i:=nth i [(Pin 220347 417 201);(Pin 220375 417 202);(Pin 220404 417 203);(Pin 220433 417 204);(Pin 220462 417 205);(Pin 220490 417 206);(Pin 220519 417 207);(Pin 220548 417 208)] (Pin 0 0 0).
Definition ld i:=nth i [(Pin 220344 415 868);(Pin 220372 415 870);(Pin 220401 415 872);(Pin 220430 415 874);(Pin 220459 415 876);(Pin 220487 415 878);(Pin 220516 415 880);(Pin 220544 415 882)] (Pin 0 0 0).
Definition stg i:=nth i [(Pin 220346 130 463);(Pin 220374 160 39);(Pin 220403 160 42);(Pin 220432 160 45);(Pin 220461 160 48);(Pin 220489 160 51);(Pin 220518 160 54);(Pin 220547 160 57)] (Pin 0 0 0).
Definition inv i:=nth i [(Pin 220345 107 218);(Pin 220373 107 266);(Pin 220402 107 297);(Pin 220431 107 325);(Pin 220460 107 350);(Pin 220488 107 372);(Pin 220517 107 391);(Pin 220546 107 401)] (Pin 0 0 0).
Definition grant i:=nth i [(Pin 220341 129 18);(Pin 220369 156 966);(Pin 220398 156 969);(Pin 220427 156 972);(Pin 220455 156 975);(Pin 220483 156 978);(Pin 220512 156 981);(Pin 220541 156 984)] (Pin 0 0 0).
Definition want i:=nth i [(Pin 220185 102 784);(Pin 220187 103 22);(Pin 220189 103 55);(Pin 220191 103 85);(Pin 220194 103 112);(Pin 220196 103 136);(Pin 220198 103 157);(Pin 220200 103 172)] (Pin 0 0 0).
Definition store i:=nth i [(Pin 219869 67 450);(Pin 219910 67 470);(Pin 219951 67 490);(Pin 219992 67 510);(Pin 220033 67 530);(Pin 220073 67 550);(Pin 220114 67 570);(Pin 220155 67 588)] (Pin 0 0 0).
Definition path i := nth i [[((Pin 223705 433 661),(Pin 223674 32 480));((Pin 223703 431 497),(Pin 223704 117 581));((Pin 223702 427 717),(Pin 223835 296 541));((Pin 223701 424 16),(Pin 58665 8 987));((Pin 223700 419 91),(Pin 223307 382 247))];
[((Pin 223721 436 950),(Pin 223728 451 928));((Pin 223720 433 662),(Pin 223677 67 429));((Pin 223718 431 498),(Pin 223719 117 641));((Pin 223717 427 718),(Pin 223835 296 541));((Pin 223716 424 17),(Pin 58665 8 987));((Pin 223715 419 92),(Pin 223357 382 248))];
[((Pin 223741 436 951),(Pin 223747 453 9));((Pin 223740 433 663),(Pin 223680 102 748));((Pin 223737 431 499),(Pin 223738 117 651));((Pin 223736 427 719),(Pin 223835 296 541));((Pin 223735 424 18),(Pin 58665 8 987));((Pin 223734 419 93),(Pin 223410 382 249))];
[((Pin 223760 436 952),(Pin 223766 453 10));((Pin 223759 433 664),(Pin 223683 107 152));((Pin 223757 431 500),(Pin 223758 117 661));((Pin 223756 427 720),(Pin 223835 296 541));((Pin 223754 424 19),(Pin 58665 8 987));((Pin 223753 419 94),(Pin 223461 382 250))];
[((Pin 223779 436 953),(Pin 223785 453 11));((Pin 223778 433 665),(Pin 223687 113 108));((Pin 223776 431 501),(Pin 223777 117 671));((Pin 223775 427 721),(Pin 223835 296 541));((Pin 223774 424 20),(Pin 58665 8 987));((Pin 223773 419 95),(Pin 223513 382 251))];
[((Pin 223798 436 954),(Pin 223806 453 12));((Pin 223797 433 666),(Pin 223690 117 563));((Pin 223795 431 502),(Pin 223796 117 681));((Pin 223794 427 722),(Pin 223835 296 541));((Pin 223793 424 21),(Pin 58665 8 987));((Pin 223792 419 96),(Pin 223565 382 252))];
[((Pin 223818 436 955),(Pin 223825 453 13));((Pin 223817 433 667),(Pin 223693 120 262));((Pin 223815 431 503),(Pin 223816 117 691));((Pin 223814 427 723),(Pin 223835 296 541));((Pin 223813 424 22),(Pin 58665 8 987));((Pin 223812 419 97),(Pin 223618 382 253))];
[((Pin 223840 436 956),(Pin 223846 453 14));((Pin 223839 433 668),(Pin 223696 123 588));((Pin 223836 431 504),(Pin 223837 117 697));((Pin 223834 427 724),(Pin 223835 296 541));((Pin 223833 424 23),(Pin 58665 8 987));((Pin 223832 419 98),(Pin 223670 382 254))]] [].
Fixpoint gates p xs z :=
 match xs with []=>p=z | (a,b)::tail=>
 at_pin a 1 /\ at_pin b 1 /\ drives p 1 (VExprBinOp VBinLAnd (ref a) (ref b)) /\ gates a tail z end.
Definition valid i :=
 id (sendp i)=nth i send 0 /\ gates (sendp i) (path i) (first i) /\
 drives (first i) 1 (VExprBinOp VBinLAnd (raw i) (ref (lsu i))) /\ at_pin (lsu i) 1 /\
 drives (lsu i) 1 (VExprBinOp VBinLAnd (ref (ld i)) (ref (stg i))) /\ at_pin (ld i) 1 /\
 drives (stg i) 1 (VExprBinOp VBinLOr (ref (inv i)) (ref (grant i))) /\ at_pin (grant i) 1 /\
 drives (inv i) 1 (VExprUniOp VUniNot (ref (want i))) /\ at_pin (want i) 1 /\
 drives (want i) 1 (VExprBinOp VBinLAnd (raw i) (ref (store i))) /\ at_pin (store i) 1 /\ at_pin (sendp i) 1.
Lemma checked i : (i<8)%nat -> valid i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H: observed d st.
Lemma passed p xs z: gates p xs z -> flag_of st p=true -> flag_of st z=true.
Proof.
 revert p. induction xs as [|[a b] xs IH];intros p G V.
 - cbn [gates] in G. now rewrite <- G.
 - destruct G as [A [B [D R]]]. apply (IH _ R).
   unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ D
      (flagbit _ _ H _ A) (flagbit _ _ H _ B))) in V. exact (proj1 (andb_prop _ _ V)).
Qed.
Lemma wanted i : (i<8)%nat -> flag_of st (want i) = (offer st i && flag_of st (store i)).
Proof.
 intro I. destruct (checked i I) as (_&_&_&_&_&_&_&_&_&_&W&S&_).
 exact (ReadRoute.bit_value d st _ _ (LdOwnerClass.both _ _ H _ _ _ _ _ W (offered d st H i I) (flagbit _ _ H _ S))).
Qed.
Lemma granted i : RobEnqueue.active st i -> flag_of st (want i)=true -> flag_of st (grant i)=true.
Proof.
 intros [I T] W. destruct (checked i I) as (K&P&F&A&L&B&O&C&N&D&_).
 apply andb_true_iff in T as [T _]. rewrite <- K in T. pose proof (passed _ _ _ P T) as V.
 unfold flag_of in V. rewrite (ReadRoute.bit_value d st _ _ (LdOwnerClass.both _ _ H _ _ _ _ _ F
    (offered d st H i I) (flagbit _ _ H _ A))) in V.
 apply andb_true_iff in V as [_ V]. unfold flag_of in V.
 pose proof (flagbit _ _ H _ D) as X. rewrite W in X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O (Stq.neg _ _ H _ _ _ N X) (flagbit _ _ H _ C)) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ L (flagbit _ _ H _ B) Y)) in V.
 exact (proj2 (andb_prop _ _ V)).
Qed.
End Net.
End StqFastTypeQSend.
