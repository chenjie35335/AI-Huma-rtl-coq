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
From Huma Require Import HumaDutGprPermitPins HumaDutStqFastTypeScMask.
Module StqFastTypeScCert.
Import StqFastTypeScMask.
Definition seed := (ReadZero.L 94796 160 310).
Definition ports : list (link * pattern) := [
 ((ReadZero.L 94797 161 433), (Join (Zero 4) (Join Probe Probe)));
 ((ReadZero.L 94798 162 361), (Join (Zero 3) (Join Probe (Zero 2))));
 ((ReadZero.L 94799 167 84), (Join (Join (Zero 3) Probe) (Join (Zero 1) Probe)));
 ((ReadZero.L 94800 190 93), (Join (Join (Zero 3) Probe) (Join Probe (Zero 1))));
 ((ReadZero.L 94801 191 71), (Join (Join (Zero 3) Probe) (Join Probe Probe)));
 ((ReadZero.L 94803 193 297), (Join (Zero 2) (Join Probe (Zero 3))));
 ((ReadZero.L 94804 196 17), (Join (Join (Zero 2) Probe) (Join (Zero 2) Probe)));
 ((ReadZero.L 94805 197 55), (Join (Zero 2) (Join (Join Probe (Zero 1)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94806 198 90), (Join (Zero 2) (Join (Join Probe (Zero 1)) (Join Probe Probe))));
 ((ReadZero.L 94807 217 126), (Join (Join (Zero 2) Probe) (Join Probe (Zero 2))));
 ((ReadZero.L 94808 221 647), (Join (Zero 2) (Join (Join Probe Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94809 246 85), (Join (Zero 2) (Join (Join Probe Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94810 247 352), (Join (Zero 2) (Join (Join Probe Probe) (Join Probe Probe))));
 ((ReadZero.L 94811 250 384), (Join (Zero 1) (Join Probe (Zero 4))));
 ((ReadZero.L 94812 251 330), (Join (Join (Zero 1) Probe) (Join (Zero 3) Probe)));
 ((ReadZero.L 94813 266 165), (Join (Zero 1) (Join (Join Probe (Zero 2)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94814 267 708), (Join (Zero 1) (Join (Join Probe (Zero 2)) (Join Probe Probe))));
 ((ReadZero.L 94815 268 134), (Join (Zero 1) (Join (Join Probe (Zero 1)) (Join Probe (Zero 2)))));
 ((ReadZero.L 94816 268 512), (Join (Join (Zero 1) Probe) (Join (Join (Zero 1) Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94817 269 631), (Join (Join (Zero 1) Probe) (Join (Join (Zero 1) Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94819 270 461), (Join (Join (Zero 1) Probe) (Join (Join (Zero 1) Probe) (Join Probe Probe))));
 ((ReadZero.L 94820 277 131), (Join (Join (Zero 1) Probe) (Join Probe (Zero 3))));
 ((ReadZero.L 94821 278 694), (Join (Zero 1) (Join (Join Probe Probe) (Join (Zero 2) Probe))));
 ((ReadZero.L 94822 279 551), (Join (Join (Zero 1) Probe) (Join (Join Probe (Zero 1)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94823 286 74), (Join (Join (Zero 1) Probe) (Join (Join Probe (Zero 1)) (Join Probe Probe))));
 ((ReadZero.L 94824 287 139), (Join (Zero 1) (Join (Join Probe Probe) (Join Probe (Zero 2)))));
 ((ReadZero.L 94825 288 239), (Join (Join (Zero 1) Probe) (Join (Join Probe Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94826 295 245), (Join (Join (Zero 1) Probe) (Join (Join Probe Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94827 296 564), (Join (Join (Zero 1) Probe) (Join (Join Probe Probe) (Join Probe Probe))));
 ((ReadZero.L 94828 298 1097), (Join Probe (Zero 5)));
 ((ReadZero.L 94829 302 873), (Join Probe (Join (Zero 4) Probe)));
 ((ReadZero.L 94830 306 544), (Join (Join Probe (Zero 3)) (Join Probe (Zero 1))));
 ((ReadZero.L 94831 309 314), (Join (Join Probe (Zero 3)) (Join Probe Probe)));
 ((ReadZero.L 94832 318 419), (Join (Join Probe (Zero 2)) (Join Probe (Zero 2))));
 ((ReadZero.L 94833 323 265), (Join Probe (Join (Join (Zero 2) Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94835 325 530), (Join Probe (Join (Join (Zero 2) Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94836 330 94), (Join Probe (Join (Join (Zero 2) Probe) (Join Probe Probe))));
 ((ReadZero.L 94837 335 164), (Join (Join Probe (Zero 1)) (Join Probe (Zero 3))));
 ((ReadZero.L 94838 339 646), (Join Probe (Join (Join (Zero 1) Probe) (Join (Zero 2) Probe))));
 ((ReadZero.L 94839 343 482), (Join (Join Probe (Zero 1)) (Join (Join Probe (Zero 1)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94840 346 494), (Join (Join Probe (Zero 1)) (Join (Join Probe (Zero 1)) (Join Probe Probe))));
 ((ReadZero.L 94841 348 584), (Join Probe (Join (Join (Zero 1) Probe) (Join Probe (Zero 2)))));
 ((ReadZero.L 94842 352 402), (Join (Join Probe (Zero 1)) (Join (Join Probe Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94843 355 542), (Join (Join Probe (Zero 1)) (Join (Join Probe Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94844 356 364), (Join (Join Probe (Zero 1)) (Join (Join Probe Probe) (Join Probe Probe))));
 ((ReadZero.L 94845 357 376), (Join Probe (Join Probe (Zero 4))));
 ((ReadZero.L 94846 358 366), (Join (Join Probe Probe) (Join (Zero 3) Probe)));
 ((ReadZero.L 94847 359 129), (Join Probe (Join (Join Probe (Zero 2)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94848 360 128), (Join Probe (Join (Join Probe (Zero 2)) (Join Probe Probe))));
 ((ReadZero.L 94849 360 560), (Join Probe (Join (Join Probe (Zero 1)) (Join Probe (Zero 2)))));
 ((ReadZero.L 94851 365 161), (Join (Join Probe Probe) (Join (Join (Zero 1) Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94852 378 61), (Join (Join Probe Probe) (Join (Join (Zero 1) Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94853 380 247), (Join (Join Probe Probe) (Join (Join (Zero 1) Probe) (Join Probe Probe))));
 ((ReadZero.L 94854 381 622), (Join (Join Probe Probe) (Join Probe (Zero 3))));
 ((ReadZero.L 94855 383 790), (Join Probe (Join (Join Probe Probe) (Join (Zero 2) Probe))));
 ((ReadZero.L 94856 384 1204), (Join (Join Probe Probe) (Join (Join Probe (Zero 1)) (Join Probe (Zero 1)))));
 ((ReadZero.L 94857 387 229), (Join (Join Probe Probe) (Join (Join Probe (Zero 1)) (Join Probe Probe))));
 ((ReadZero.L 94858 389 112), (Join Probe (Join (Join Probe Probe) (Join Probe (Zero 2)))));
 ((ReadZero.L 94859 391 707), (Join (Join Probe Probe) (Join (Join Probe Probe) (Join (Zero 1) Probe))));
 ((ReadZero.L 94860 393 125), (Join (Join Probe Probe) (Join (Join Probe Probe) (Join Probe (Zero 1)))));
 ((ReadZero.L 94861 399 221), (Join (Join Probe Probe) (Join (Join Probe Probe) (Join Probe Probe))))].
Fixpoint ok i l ps :=
 match ps with
 | [] => i=64 /\ id l=94861
 | (r,p)::ts=>i<64 /\ certified i p /\ drives r 6 (VExprBinOp VBinBOr (op l) (expr p i)) /\ ok (i+1) r ts
 end.
Fixpoint legal p := match p with
 | Zero w=>0<?w | Probe=>true
 | Join u v=>legal u && legal v && (0<?width u) && (0<?width v) && (width v<?2^32) end.
Lemma sound p : legal p=true -> valid p.
Proof.
 induction p;cbn [valid legal];[apply Z.ltb_lt|auto|].
 rewrite !andb_true_iff,!Z.ltb_lt;tauto.
Qed.
Fixpoint verify i l ps :=
 match ps with
 | [] => (i=?64) && (id l=?94861)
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
Lemma cert : ok 3 seed ports.
Proof. apply extract. vm_compute;reflexivity. Qed.
End StqFastTypeScCert.
