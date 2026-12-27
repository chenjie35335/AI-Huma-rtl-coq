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
From Huma Require Import HumaDutStqFastTypeScMask HumaDutStqFastTypeScCert HumaDutStqFastTypeScEncoder HumaDutGprPermitPins.
Module StqFastTypeQCutMask.
Import StqFastTypeScMask StqFastTypeScCert.
Definition selection (_:nat):=(ReadZero.L 117471 518 1017).
Definition encoder (_:nat):=(ReadZero.L 117541 784 221).
Definition bottom (_:nat):=(ReadZero.L 117473 521 129).
Definition ports (_:nat):=combine [(ReadZero.L 117474 523 2);(ReadZero.L 117476 524 237);(ReadZero.L 117477 525 155);(ReadZero.L 117478 526 952);(ReadZero.L 117479 531 491);(ReadZero.L 117480 534 29);(ReadZero.L 117482 537 17);(ReadZero.L 117483 539 259);(ReadZero.L 117484 540 452);(ReadZero.L 117485 543 770);(ReadZero.L 117486 564 681);(ReadZero.L 117488 567 971);(ReadZero.L 117489 570 54);(ReadZero.L 117490 573 39);(ReadZero.L 117491 574 1036);(ReadZero.L 117492 577 147);(ReadZero.L 117494 579 585);(ReadZero.L 117495 584 853);(ReadZero.L 117496 586 117);(ReadZero.L 117497 619 252);(ReadZero.L 117498 620 640);(ReadZero.L 117500 621 730);(ReadZero.L 117501 623 104);(ReadZero.L 117502 640 14);(ReadZero.L 117503 641 472);(ReadZero.L 117504 642 661);(ReadZero.L 117505 643 571);(ReadZero.L 117506 644 353);(ReadZero.L 117507 649 117);(ReadZero.L 117508 649 755);(ReadZero.L 117509 650 990);(ReadZero.L 117511 743 181);(ReadZero.L 117512 744 466);(ReadZero.L 117513 745 256);(ReadZero.L 117514 754 35);(ReadZero.L 117515 756 256);(ReadZero.L 117516 763 164);(ReadZero.L 117517 765 183);(ReadZero.L 117518 765 811);(ReadZero.L 117519 766 585);(ReadZero.L 117520 767 856);(ReadZero.L 117521 768 676);(ReadZero.L 117522 775 401);(ReadZero.L 117523 775 1141);(ReadZero.L 117524 777 350);(ReadZero.L 117525 778 612);(ReadZero.L 117527 779 192);(ReadZero.L 117528 779 675);(ReadZero.L 117529 779 1088);(ReadZero.L 117530 780 401);(ReadZero.L 117531 781 318);(ReadZero.L 117532 781 726);(ReadZero.L 117533 781 1004);(ReadZero.L 117534 782 168);(ReadZero.L 117535 782 451);(ReadZero.L 117536 782 603);(ReadZero.L 117537 782 752);(ReadZero.L 117538 783 22);(ReadZero.L 117539 783 170);(ReadZero.L 117540 784 43);(ReadZero.L 117541 784 221)] (map snd StqFastTypeScCert.ports).
Lemma shape j : (j<1)%nat -> atwidth (selection j) 64.
Proof. intro J. do 1 (destruct j;[vm_compute;auto|]);lia. Qed.
Section Port.
Variable j:nat.
Hypothesis J:(j<1)%nat.
Local Notation selected := (selection j).
Fixpoint expr p i := match p with
 | Zero w=>RV.lit w 0 | Probe=>tap_expr 1 (t selected 64 i)
 | Join u v=>join (width u+width v) (width v) (expr u i) (expr v i) end.
Definition chosen st i := Z.testbit (word st (id selected)) i.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read i p : valid p -> 0<=i<64 ->
 good d st (width p) (expr p i) (num p (chosen st i)).
Proof.
 induction p as [n| |a A b B];cbn [valid width expr num];intros V I.
 - split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
 - pose proof (RobFlags.bit_at d st H (t selected 64 i)
      ltac:(split;[exact (shape _ J)|cbn [t offset size];lia])) as F.
   change (ev d st (tap_expr 1 (t selected 64 i))=value 1
     (Z.b2z (bitSlice (word st (id selected)) i (i+1)=?1))) in F.
   rewrite Reclaim.extract in F by lia. split;[destruct (chosen _ _);cbn;lia|exact F].
 - destruct V as (P & Q & R & S). exact (LoadAddress.combine _ _ _ _ _ _ _ _ R S (A P I) (B Q I)).
Qed.
Definition mask st i := if chosen st i then i else 0.
Lemma piece i p : certified i p -> 0<=i<64 ->
 good d st 6 (expr p i) (mask st i).
Proof.
 intros (V & W & X & Y) I. pose proof (read i p V I) as R. rewrite W in R.
 unfold mask. destruct (chosen st i);[now rewrite X in R|now rewrite Y in R].
Qed.
End Circuit.
Fixpoint ok i l ps :=
 match ps with
 | [] => i=64 /\ id l=id (encoder j)
 | (r,p)::ts=>i<64 /\ certified i p /\ drives r 6 (VExprBinOp VBinBOr (op l) (expr p i)) /\ ok (i+1) r ts
 end.
Fixpoint verify i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?id (encoder j))
 | (r,p)::ts=>(i<?64) && legal p && (width p=?6) && (num p true=?i) && (num p false=?0) &&
    GprPermitFast.drives_b (row_at cells) r 6 (VExprBinOp VBinBOr (op l) (expr p i)) && verify (i+1) r ts
 end.
Lemma extract i l ps : verify i l ps=true -> ok i l ps.
Proof.
 revert i l. induction ps as [|[r p] ps IH];intros i l;cbn [verify ok].
 - rewrite andb_true_iff,!Z.eqb_eq;auto.
 - rewrite !andb_true_iff,Z.ltb_lt,!Z.eqb_eq. intros [[[[[[A B] C] D] E] F] G].
   exact (conj A (conj (conj (sound _ B) (conj C (conj D E)))
    (conj (GprPermitFast.drives_ok _ _ _ _ F) (IH _ _ G)))).
Qed.
End Port.
Lemma cert j : (j<1)%nat -> ok j 3 (bottom j) (ports j).
Proof. intro J. apply extract. do 1 (destruct j;[vm_compute;reflexivity|]);lia. Qed.
End StqFastTypeQCutMask.
