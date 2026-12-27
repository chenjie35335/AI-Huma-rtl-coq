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
From Huma Require Import HumaDutSpecMap.
Module SpecCache.
Import StateNextMap StateNextFresh SpecMap.
Section Cache.
Variable f:WbRobMask.lookup_fn.
Definition step x i := WbRobMask.eqn_at f (atn (merged x) i) 7
  (lor (op (combined x i)) (op (atn (masked x) (S i)))).
Definition request_lane x i:=
 WbRobMask.eqn_at f (atn (compares x) i) 1 (eqn i (arch x)) /\
 WbRobMask.eqn_at f (atn (requests x) i) 1 (land (op (enable i)) (op (atn (compares x) i))) /\
 WbRobMask.eqn_at f (atn (masked x) i) 7 (land (op (origin (port (7-i)))) (spread (tap_expr 1 (sel x i)))).
Definition checked x:=
 List.length (requests x)=8%nat /\ 0<=arch x<33 /\
 all (request_lane x) 8 /\
 WbRobMask.eqn_at f (inverted x) 8 (VExprUniOp VUniNeg (RV.resize 8 (request x))) /\
 WbRobMask.eqn_at f (incremented x) 8 (VExprBinOp VBinAdd (op (inverted x)) (RV.lit 8 1)) /\
 WbRobMask.eqn_at f (lowest x) 8 (land (request x) (op (incremented x))) /\
 WbRobMask.eqn_at f (active x) 1 (VExprUniOp VUniOr (request x)) /\
 all (step x) 7 /\
 WbRobMask.eqn_at f (result x) 7 (VExprCond (op (active x)) (op (combined x 7)) (node (oldtag x))).
Definition trace i x:=
 arch x=Z.of_nat i /\ oldtag x=id (MoveTree.slot i) /\
 result x=next_pin i /\ checked x.
End Cache.
Lemma restore ps i x:trace (WbRobMask.cache ps) i x -> SpecMap.trace i x.
Proof.
 unfold trace,checked. cbn [all]. unfold request_lane,step,WbRobMask.eqn_at.
 rewrite !WbRobMask.cache_ok. exact (fun h=>h).
Qed.
Lemma rows ps xs:Forall (fun p=>trace (WbRobMask.cache ps) (fst p) (snd p)) xs ->
 Forall (fun p=>SpecMap.trace (fst p) (snd p)) xs.
Proof. apply Forall_impl. intros p. apply restore. Qed.
End SpecCache.
