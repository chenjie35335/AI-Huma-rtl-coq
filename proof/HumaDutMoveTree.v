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
Module MoveTree.
Import StateNextMuxTree StateNextMap.
Definition addresses:=[(L 256320 863%nat 238%nat);(L 256349 863%nat 267%nat);(L 256378 863%nat 296%nat);(L 256407 863%nat 325%nat);(L 256436 863%nat 354%nat);(L 256465 863%nat 383%nat);(L 256494 863%nat 412%nat);(L 256523 863%nat 441%nat)].
Definition tags:=[(L 256567 863%nat 485%nat);(L 256578 863%nat 496%nat);(L 256589 863%nat 507%nat);(L 256593 863%nat 511%nat);(L 256594 863%nat 512%nat);(L 256595 863%nat 513%nat);(L 256596 863%nat 514%nat);(L 256597 863%nat 515%nat);(L 256598 863%nat 516%nat);(L 256599 863%nat 517%nat);(L 256568 863%nat 486%nat);(L 256569 863%nat 487%nat);(L 256570 863%nat 488%nat);(L 256571 863%nat 489%nat);(L 256572 863%nat 490%nat);(L 256573 863%nat 491%nat);(L 256574 863%nat 492%nat);(L 256575 863%nat 493%nat);(L 256576 863%nat 494%nat);(L 256577 863%nat 495%nat);(L 256579 863%nat 497%nat);(L 256580 863%nat 498%nat);(L 256581 863%nat 499%nat);(L 256582 863%nat 500%nat);(L 256583 863%nat 501%nat);(L 256584 863%nat 502%nat);(L 256585 863%nat 503%nat);(L 256586 863%nat 504%nat);(L 256587 863%nat 505%nat);(L 256588 863%nat 506%nat);(L 256590 863%nat 508%nat);(L 256591 863%nat 509%nat);(L 256592 863%nat 510%nat)].
Definition addr i:=nth i addresses (L 0 0 0).
Definition slot k:=nth k tags (L 0 0 0).
Definition sel i k:=match k with O=>not5 (op (addr i)) | S _=>
 VExprBinOp VBinEq (op (addr i)) (RV.lit 6 (Z.of_nat k)) end.
Fixpoint wired f i tr:=match tr with
| Leaf o s k => (k<33)%nat /\ WbRobMask.shape f (slot k) 7 /\
 WbRobMask.eqn_at f s 1 (sel i k) /\
 WbRobMask.eqn_at f o 7 (land (op (slot k)) (spread (op s)))
| Join o x y=>WbRobMask.eqn_at f o 7 (VExprBinOp VBinBOr (op (root x)) (op (root y))) /\
 wired f i x /\ wired f i y end.
Lemma restore ps i tr : wired (WbRobMask.cache ps) i tr -> wired (row_at cells) i tr.
Proof.
 induction tr as [o s k|o x X y Y];cbn [wired].
 - intros A. unfold WbRobMask.shape,WbRobMask.eqn_at in *. rewrite !WbRobMask.cache_ok in A. exact A.
 - intros (A & B & C). split;[|auto]. unfold WbRobMask.eqn_at in *. now rewrite WbRobMask.cache_ok in A.
Qed.
Fixpoint indices tr:=match tr with Leaf _ _ k=>[k] | Join _ x y=>indices x++indices y end.
Definition pages:=[2;3;17;18;19;20;21;67;102;103;107;113;114;117;120;123;129;130;132;134;156;160;161;162;163;168;190;193;195;196;197;198;218;222;247;250;254;267;268;863]%nat.
Definition cert i tr:=
 id (root tr)=id (StateNextFresh.alias_key (StateNextFresh.port i)) /\
 atwidth (addr i) 6 /\ indices tr=seq 0 33 /\ wired (row_at cells) i tr.
End MoveTree.
