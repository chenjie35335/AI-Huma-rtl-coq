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
From Huma Require Import HumaDutMatchFtqLogic HumaDutLoadAddress HumaDutGprIqCount HumaDutRobDoneTally.
Module GprIqSpace.
Definition available st:=word st 22097.
Definition limit st:=if Z.gtb (available st) 7 then 7 else available st.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma capped : G 7 (node 15820) (limit st).
Proof.
 assert (A:G 7 (node 22097) (available st)) by exact (PhysicalPc.get _ _ H 22097 7 360 429 ltac:(vm_compute;auto)).
 assert (T:B 15819 (Z.gtb (available st) 7)).
 { assert (P:drives (L 15819 365 89) 1 (VExprBinOp VBinGt (node 22097) (RV.lit 7 7))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ P). destruct A as [R V].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
   change (value 1 (Z.land ((Z.b2z (Z.gtb (available st mod 2^7) 7) mod 2) mod 2) 1) =
     value 1 (Z.b2z (Z.gtb (available st) 7))).
   rewrite (Z.mod_small _ _ R). destruct (Z.gtb _ _);reflexivity. }
 assert (P:drives (L 15820 377 71) 7 (VExprCond (node 15819) (RV.lit 7 7) (node 22097))) by (vm_compute;reflexivity).
 exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 7 _ P ltac:(lia) T ltac:(split;[lia|reflexivity]) A).
Qed.
Lemma bounded : limit st<=7.
Proof.
 unfold limit. rewrite Z.gtb_ltb. destruct (Z.ltb_spec 7 (available st));lia.
Qed.
Lemma room : B 223628 (GprIqRank.rank st 7 <? limit st).
Proof.
 assert (P:drives (L 223628 379 148) 1
   (VExprBinOp VBinLt (join 7 4 (RV.lit 3 0) (node 223626)) (node 15820))) by (vm_compute;reflexivity).
 set (x:=GprIqRank.rank st 7).
 assert (T:G 4 (node 223626) x) by exact (GprIqRank.total d st H 7 ltac:(lia)).
 pose proof (LoadAddress.combine d st 3 4 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity]) T) as V.
 rewrite Done.joined in V by (try lia;exact (proj1 T)).
 change (G 7 (join 7 4 (RV.lit 3 0) (node 223626)) x) in V.
 destruct V as [X Y]. destruct capped as [C D].
 apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
 unfold ev in Y,D. rewrite Y,D.
 change (value 1 (Z.land ((Z.b2z ((x mod 2^7) <? (limit st mod 2^7)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (x <? limit st))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ C). destruct (_ <? _);reflexivity.
Qed.
Lemma passed : RobEnqueue.active st 7 -> flag st 223670=true.
Proof.
 intros [_ T].
 assert (C:Done.implies_one d st 223833 (flag st 223670=true)).
 { exists (flag st 223832 && flag st 223670). split;[|rewrite andb_true_iff;tauto].
   exact (CsrIrq.land _ _ H 223833 424 23 223832 223670 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 223832 419 98 ltac:(vm_compute;auto)) (tap_bit _ _ H 223670 382 254 ltac:(vm_compute;auto))). }
 pose proof (Done.gate _ _ H 223834 427 724 223833 58665 8 987 _ C ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as D.
 pose proof (Done.gate _ _ H 223836 431 504 223834 223835 296 541 _ D ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as E.
 pose proof (Done.gate _ _ H 223839 433 668 223836 223837 117 697 _ E ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as F.
 pose proof (Done.gate _ _ H 223840 436 956 223839 223696 123 588 _ F ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as U.
 destruct (Done.gate _ _ H 223847 455 302 223840 223846 453 14 _ U ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as [b [V X]].
 apply X. rewrite <- (ReadRoute.bit_value _ _ _ _ V). exact (proj1 (proj1 (andb_true_iff _ _) T)).
Qed.
End Circuit.
End GprIqSpace.
