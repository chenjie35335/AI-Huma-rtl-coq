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
From Huma Require Import HumaDutStqFastTypeTree HumaDutGprPermitPins.
Module StqFastTypeCert.
Import WbRobMask GprPermitFast StqFastTypeTree.
Fixpoint gate_b f q g :=
  match g with
  | Loose l => shape_b f l 1
  | Off l r => shape_b f r 1 && drives_b f l 1 (band (RV.lit 1 0) (op r))
  | Compare l c => ((0 <=? c) && (c <? 128)) &&
                   drives_b f l 1 (test q c)
  | Gate l a r => negb (primary a) && gate_b f q a && proper_b f r && drives_b f l 1 (band (op (pin a)) (tap_expr 1 r))
  end.
Lemma gate_ok f q g : gate_b f q g=true -> control f q g.
Proof.
  induction g;cbn [gate_b control].
  - apply shape_ok.
  - rewrite andb_true_iff. intros [A B]. split;[now apply shape_ok|now apply drives_ok].
  - rewrite andb_true_iff. intros [A B]. split;[assumption|now apply drives_ok].
  - rewrite !andb_true_iff. intros [[[G A] B] C]. split;[now apply negb_true_iff|]. split;[auto|]. split;[exact (proper_ok _ _ B)|now apply drives_ok].
Qed.
Fixpoint tree_b f q v :=
 match v with
 | Blank l c => drives_b f l 22 (band (RV.lit 22 c) (RV.lit 22 0))
 | Mask l c g => let h:=upper (c mod 2^22) in ((h=?0)||sealed g) && (neutral h||primary g) &&
     gate_b f q g && drives_b f l 22 (band (RV.lit 22 c) (spread (op (pin g))))
 | Union l a b => tree_b f q a && tree_b f q b &&
     drives_b f l 22 (VExprBinOp VBinBOr (op (root a)) (op (root b)))
 end.
Lemma tree_ok f q v : tree_b f q v=true -> tree f q v.
Proof.
  induction v;cbn [tree_b tree].
  - apply drives_ok.
  - rewrite !andb_true_iff. intros [[[G A] B] C]. split;[exact G|]. split;[exact A|]. split;[now apply gate_ok|now apply drives_ok].
  - rewrite !andb_true_iff. intros [[A B] C]. split;[auto|]. split;[auto|now apply drives_ok].
Qed.
Definition checked_b f x :=
  shape_b f (queue x) 43 && tree_b f (queue x) (bits x) &&
  drives_b f (raw x) 5 (band (tap_expr 5 (t (root (bits x)) 22 17)) (repeat5 (op (valid x)))) &&
  (expect (bits x) 3=?5) && (expect (bits x) 35=?6) && (expect (bits x) 99=?4).
Definition fault f x :=
  eqn_at f (valid x) 1 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 (t (queue x) 43 10)))).
Lemma checked_ok f x : checked_b f x=true -> fault f x -> checked f x.
Proof.
  unfold checked_b. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[A B] C] D] E] F] Y.
  exact (conj (shape_ok _ _ _ A) (conj (tree_ok _ _ _ B) (conj Y
    (conj (drives_ok _ _ _ _ C) (conj D (conj E F)))))).
Qed.
End StqFastTypeCert.
