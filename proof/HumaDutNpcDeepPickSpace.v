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
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutGprIqCapacity HumaDutNpcDeepPickRequest.
Module NpcDeepPickSpace.
Import ReadZero.
Record row := Row {ka:link; kb:link; kc:link; kd:link; ke:link; kr:link; ks:link; kt:link; ku:link; kv:link; kinv:link; kvec:link; kaccept:link; ktick:link; kg0:link; kx1:link; kg1:link; kx2:link; kg2:link; kx3:link; kg3:link; kx4:link; kg4:link; kx5:link; kg5:link}.
Definition rows:=[Row (L 223562 270 392) (L 223553 190 553) (L 223543 379 169) (L 223533 379 158) (L 223523 379 146) (L 220079 67 538) (L 220073 67 550) (L 220073 67 550) (L 220069 67 549) (L 223189 114 61) (L 223563 117 680) (L 223564 380 769) (L 223565 382 252) (L 223792 419 96) (L 223793 424 21) (L 58665 8 987) (L 223794 427 722) (L 223835 296 541) (L 223795 431 502) (L 223796 117 681) (L 223797 433 666) (L 223690 117 563) (L 223798 436 954) (L 223806 453 12) (L 223807 455 300);
Row (L 223615 270 393) (L 223605 190 554) (L 223595 379 170) (L 223585 379 159) (L 223575 379 147) (L 220120 67 558) (L 220114 67 570) (L 220114 67 570) (L 220110 67 569) (L 223209 114 70) (L 223616 117 690) (L 223617 380 770) (L 223618 382 253) (L 223812 419 97) (L 223813 424 22) (L 58665 8 987) (L 223814 427 723) (L 223835 296 541) (L 223815 431 503) (L 223816 117 691) (L 223817 433 667) (L 223693 120 262) (L 223818 436 955) (L 223825 453 13) (L 223826 455 301);
Row (L 223667 270 394) (L 223657 190 555) (L 223647 379 171) (L 223638 379 160) (L 223628 379 148) (L 220160 67 576) (L 220155 67 588) (L 220155 67 588) (L 220151 67 587) (L 223229 114 76) (L 223668 117 696) (L 223669 380 771) (L 223670 382 254) (L 223832 419 98) (L 223833 424 23) (L 58665 8 987) (L 223834 427 724) (L 223835 296 541) (L 223836 431 504) (L 223837 117 697) (L 223839 433 668) (L 223696 123 588) (L 223840 436 956) (L 223846 453 14) (L 223847 455 302)].

Definition z:=L 0 0 0.
Definition lane i:=nth (i-5) rows (Row z z z z z z z z z z z z z z z z z z z z z z z z z).
Definition data p:=GprIqCapacity.five (ka p) (kb p) (kc p) (kd p) (ke p).
Definition need p:=GprIqCapacity.five (kr p) (ks p) (kt p) (ku p) (kv p).
Definition step x y g := atwidth y 1 /\ drives g 1 (la (op x) (op y)).
Definition wired i := let p:=lane i in
 atwidth (ka p) 1 /\ atwidth (kb p) 1 /\ atwidth (kc p) 1 /\ atwidth (kd p) 1 /\ atwidth (ke p) 1 /\ atwidth (kr p) 1 /\ atwidth (ks p) 1 /\ atwidth (kt p) 1 /\ atwidth (ku p) 1 /\ atwidth (kv p) 1 /\
 drives (kinv p) 5 (VExprUniOp VUniNeg (RV.resize 5 (need p))) /\
 drives (kvec p) 5 (VExprBinOp VBinBOr (data p) (op (kinv p))) /\
 drives (kaccept p) 1 (VExprUniOp VUniAnd (op (kvec p))) /\
 step (ktick p) (kaccept p) (kg0 p) /\ atwidth (ktick p) 1 /\
 step (kg0 p) (kx1 p) (kg1 p) /\
 step (kg1 p) (kx2 p) (kg2 p) /\
 step (kg2 p) (kx3 p) (kg3 p) /\
 step (kg3 p) (kx4 p) (kg4 p) /\
 step (kg4 p) (kx5 p) (kg5 p) /\
 id (kg5 p)=nth i RobTally.send 0 /\ id (kr p)=Stq.id (NpcDeepPickRequest.fire i) /\
 drives (ka p) 1 (VExprBinOp VBinLt
  (join 7 4 (RV.lit 3 0) (node (Stq.id (NpcDeepPickRank.acc i 7)))) (node 32477)).
Definition ps := [270;190;379;67;114;117;380;382;419;424;8;427;296;431;433;436;453;455;120;123]%nat.
Definition stage f x y g:=shape_b f y 1 && drives_b f g 1 (la (op x) (op y)).
Definition check f i := let p:=lane i in
 shape_b f (ka p) 1 && shape_b f (kb p) 1 && shape_b f (kc p) 1 && shape_b f (kd p) 1 && shape_b f (ke p) 1 && shape_b f (kr p) 1 && shape_b f (ks p) 1 && shape_b f (kt p) 1 && shape_b f (ku p) 1 && shape_b f (kv p) 1 &&

 drives_b f (kvec p) 5 (VExprBinOp VBinBOr (data p) (op (kinv p))) &&

 stage f (ktick p) (kaccept p) (kg0 p) && shape_b f (ktick p) 1 &&
 stage f (kg0 p) (kx1 p) (kg1 p) &&
 stage f (kg1 p) (kx2 p) (kg2 p) &&
 stage f (kg2 p) (kx3 p) (kg3 p) &&
 stage f (kg3 p) (kx4 p) (kg4 p) &&
 stage f (kg4 p) (kx5 p) (kg5 p) &&
 
 drives_b f (ka p) 1 (VExprBinOp VBinLt
  (join 7 4 (RV.lit 3 0) (node (Stq.id (NpcDeepPickRank.acc i 7)))) (node 32477)).

Lemma grouped : let f:=WbRobMask.cache ps in check f 5 && check f 6 && check f 7=true.
Proof. vm_compute;reflexivity. Qed.
Lemma special i : (5<=i<8)%nat -> let p:=lane i in
 drives (kinv p) 5 (VExprUniOp VUniNeg (RV.resize 5 (need p))) /\
 drives (kaccept p) 1 (VExprUniOp VUniAnd (op (kvec p))) /\
 id (kg5 p)=nth i RobTally.send 0 /\ id (kr p)=Stq.id (NpcDeepPickRequest.fire i).
Proof.
 intros I. assert (i=5%nat \/ i=6%nat \/ i=7%nat) by lia.
 destruct H as [->|[->| ->]];vm_compute;repeat split.
Qed.
Local Opaque WbRobMask.cache shape_b drives_b.
Lemma ports i : (5<=i<8)%nat -> wired i.
Proof.
 intros I. assert (C:check (WbRobMask.cache ps) i=true).
 { pose proof grouped as G. apply andb_true_iff in G as [G D]. apply andb_true_iff in G as [A B].
   assert (i=5%nat \/ i=6%nat \/ i=7%nat) by lia.
   destruct H as [->|[->| ->]];assumption. }
 destruct (special _ I) as (A & B & D & E).
 unfold check,stage in C. rewrite !andb_true_iff in C.
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
 repeat match goal with
 | H:shape_b _ _ _=true |- _=>apply GprPositiveMask.width in H
 | H:drives_b _ _ _ _=true |- _=>apply GprPositiveMask.extract in H
 end.
 unfold wired,step. repeat first [assumption|split].
Qed.
End NpcDeepPickSpace.
