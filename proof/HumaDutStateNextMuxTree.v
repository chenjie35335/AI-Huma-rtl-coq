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
Module StateNextMuxTree.
Import StateNextGrant.
Definition window k := L (213484+2*Z.of_nat k) 67 (402+k).
Definition tag st k := word st (id (window k)).
Definition mux7 e := let double:=join 2 1 e e in join 7 4 (join 3 2 e double) (join 4 2 double double).
Inductive tree :=
| Leaf (result sel:link) (rank:nat)
| Join (result:link) (a b:tree).
Definition root tr := match tr with Leaf l _ _ | Join l _ _ => l end.
Definition part k i := t (granted (line k)) 8 (Z.of_nat i).
Fixpoint checked f i tr :=
  match tr with
  | Leaf o s k =>
      (k<8)%nat /\ WbRobMask.shape f (window k) 7 /\
      WbRobMask.eqn_at f s 1 (VExprBinOp VBinBAnd (tap_expr 1 (part k i)) (op (available (line k)))) /\
      WbRobMask.eqn_at f o 7 (VExprBinOp VBinBAnd (op (window k)) (mux7 (op s)))
  | Join o x y =>
      WbRobMask.eqn_at f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) /\
      checked f i x /\ checked f i y end.
Lemma restore ps i tr : checked (WbRobMask.cache ps) i tr -> checked (row_at cells) i tr.
Proof.
  induction tr as [o s k|o x X y Y];cbn [checked].
  - intros A. unfold WbRobMask.shape,WbRobMask.eqn_at in *. rewrite !WbRobMask.cache_ok in A. exact A.
  - intros (A & B & C). split;[|auto]. unfold WbRobMask.eqn_at in *. now rewrite WbRobMask.cache_ok in A.
Qed.
Definition paths := [
 (Join (L 175640 504 452) (Join (L 175629 501 110) (Join (L 175620 482 588) (Join (L 175610 470 680) (Join (L 175602 456 40) (Join (L 175593 445 893) (Join (L 175582 428 95) (Leaf (L 175568 407 349) (L 175493 405 11) 0) (Leaf (L 175578 425 112) (L 175500 419 400) 1)) (Leaf (L 175586 441 1064) (L 175509 439 463) 2)) (Leaf (L 175597 454 344) (L 175517 452 626) 3)) (Leaf (L 175606 466 666) (L 175525 465 11) 4)) (Leaf (L 175615 481 701) (L 175534 477 110) 5)) (Leaf (L 175624 492 371) (L 175541 487 91) 6)) (Leaf (L 175634 503 708) (L 175550 502 815) 7));
 (Join (L 175804 504 453) (Join (L 175795 501 111) (Join (L 175785 482 589) (Join (L 175777 470 681) (Join (L 175766 456 41) (Join (L 175757 445 894) (Join (L 175749 428 96) (Leaf (L 175735 407 350) (L 175657 405 12) 0) (Leaf (L 175744 425 113) (L 175667 419 401) 1)) (Leaf (L 175753 441 1065) (L 175674 439 464) 2)) (Leaf (L 175763 454 345) (L 175682 452 627) 3)) (Leaf (L 175771 466 667) (L 175691 465 12) 4)) (Leaf (L 175781 481 702) (L 175698 477 111) 5)) (Leaf (L 175789 492 372) (L 175707 487 92) 6)) (Leaf (L 175800 503 710) (L 175715 502 816) 7));
 (Join (L 175969 504 454) (Join (L 175960 501 112) (Join (L 175952 482 590) (Join (L 175941 470 682) (Join (L 175933 456 42) (Join (L 175923 445 895) (Join (L 175914 428 97) (Leaf (L 175901 407 351) (L 175823 405 13) 0) (Leaf (L 175909 425 114) (L 175833 419 402) 1)) (Leaf (L 175919 441 1066) (L 175841 439 465) 2)) (Leaf (L 175928 454 346) (L 175849 452 628) 3)) (Leaf (L 175937 466 668) (L 175855 465 13) 4)) (Leaf (L 175948 481 703) (L 175865 477 112) 5)) (Leaf (L 175956 492 373) (L 175872 487 93) 6)) (Leaf (L 175965 503 712) (L 175881 502 817) 7));
 (Join (L 176135 504 455) (Join (L 176126 501 113) (Join (L 176117 482 591) (Join (L 176106 470 683) (Join (L 176098 456 43) (Join (L 176088 445 896) (Join (L 176080 428 98) (Leaf (L 176066 407 352) (L 175989 405 14) 0) (Leaf (L 176075 425 115) (L 175998 419 403) 1)) (Leaf (L 176084 441 1067) (L 176006 439 466) 2)) (Leaf (L 176093 454 347) (L 176014 452 629) 3)) (Leaf (L 176103 466 669) (L 176022 465 14) 4)) (Leaf (L 176111 481 704) (L 176031 477 113) 5)) (Leaf (L 176121 492 374) (L 176039 487 94) 6)) (Leaf (L 176130 503 714) (L 176047 502 818) 7));
 (Join (L 176299 504 456) (Join (L 176290 501 114) (Join (L 176281 482 592) (Join (L 176271 470 684) (Join (L 176261 456 44) (Join (L 176252 445 897) (Join (L 176243 428 99) (Leaf (L 176231 407 353) (L 176153 405 15) 0) (Leaf (L 176238 425 116) (L 176162 419 404) 1)) (Leaf (L 176247 441 1068) (L 176170 439 467) 2)) (Leaf (L 176257 454 348) (L 176177 452 630) 3)) (Leaf (L 176265 466 670) (L 176186 465 15) 4)) (Leaf (L 176276 481 705) (L 176194 477 114) 5)) (Leaf (L 176285 492 375) (L 176203 487 95) 6)) (Leaf (L 176295 503 716) (L 176211 502 819) 7));
 (Join (L 176464 504 457) (Join (L 176456 501 115) (Join (L 176447 482 593) (Join (L 176437 470 685) (Join (L 176429 456 45) (Join (L 176418 445 898) (Join (L 176410 428 100) (Leaf (L 176398 407 354) (L 176320 405 16) 0) (Leaf (L 176406 425 117) (L 176327 419 405) 1)) (Leaf (L 176415 441 1069) (L 176334 439 468) 2)) (Leaf (L 176422 454 349) (L 176344 452 631) 3)) (Leaf (L 176433 466 671) (L 176351 465 16) 4)) (Leaf (L 176441 481 706) (L 176361 477 115) 5)) (Leaf (L 176451 492 376) (L 176369 487 96) 6)) (Leaf (L 176460 503 718) (L 176377 502 820) 7));
 (Join (L 176631 504 458) (Join (L 176620 501 116) (Join (L 176612 482 594) (Join (L 176604 470 686) (Join (L 176593 456 46) (Join (L 176585 445 899) (Join (L 176576 428 101) (Leaf (L 176563 407 355) (L 176485 405 17) 0) (Leaf (L 176571 425 118) (L 176493 419 406) 1)) (Leaf (L 176580 441 1070) (L 176501 439 469) 2)) (Leaf (L 176589 454 350) (L 176508 452 632) 3)) (Leaf (L 176599 466 672) (L 176518 465 17) 4)) (Leaf (L 176608 481 707) (L 176526 477 116) 5)) (Leaf (L 176617 492 377) (L 176534 487 97) 6)) (Leaf (L 176625 503 720) (L 176543 502 821) 7));
 (Join (L 176795 504 460) (Join (L 176787 501 117) (Join (L 176778 482 595) (Join (L 176769 470 687) (Join (L 176759 456 47) (Join (L 176750 445 900) (Join (L 176741 428 102) (Leaf (L 176729 407 356) (L 176650 405 18) 0) (Leaf (L 176737 425 119) (L 176658 419 407) 1)) (Leaf (L 176745 441 1071) (L 176667 439 470) 2)) (Leaf (L 176755 454 351) (L 176674 452 633) 3)) (Leaf (L 176764 466 673) (L 176684 465 18) 4)) (Leaf (L 176774 481 708) (L 176692 477 117) 5)) (Leaf (L 176783 492 378) (L 176701 487 98) 6)) (Leaf (L 176791 503 722) (L 176707 502 822) 7))].
Definition pages := [67;405;407;419;425;428;439;441;445;452;454;456;465;466;470;477;481;482;487;492;501;502;503;504]%nat.
Definition path i := nth i paths (Leaf none none 0).
Lemma correct i : (i<8)%nat ->
  root (path i)=StateNextFresh.free (StateNextFresh.port i) /\ checked (row_at cells) i (path i).
Proof.
  intro I. do 8 (destruct i;[split;[reflexivity|apply (restore pages);vm_compute;repeat split;lia]|]);lia.
Qed.
End StateNextMuxTree.
