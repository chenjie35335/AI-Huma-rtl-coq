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
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally HumaDutRobDoneOffers HumaDutRobDoneSend HumaDutRobDoneHead.
From Huma Require Import HumaDutGprIqCount HumaDutGprIqCompare HumaDutGprIqSelect HumaDutGprOpIqRoute
 HumaDutGprIqOneHot HumaDutGprIqHistory HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprIqOrder
 HumaDutGprIqExclusive HumaDutGprIqActive HumaDutGprIqRequest HumaDutGprIqDispatch HumaDutGprIqGrant.
From Huma Require Import HumaDutGprOpSelect HumaDutCsrPathMux HumaDutRobDoneOrder HumaDutRobDoneStall HumaDutRobDoneTally HumaDutRobDoneGrant.
From Huma Require Import HumaDutCsrPathSerial HumaDutRobDoneSpan.
Module CsrPathSerialFirst.
Import CsrPathSerial RobTally GprOpSelect.
Definition older i := nth i [0;0;223731;223750;223769;223789;223809;223829] 0.
Definition bits (i:nat) := Tap 235779 8 (Some 0) 848 1138.
Definition lead i:=if Nat.eqb i 1 then RobTally.raw 0 else node (older i).
Definition earlier i:=VExprUniOp VUniOr
 (join 8 (Z.of_nat i) (RV.lit (8-Z.of_nat i) 0) (tap_expr (Z.of_nat i) (bits i))).
Lemma gates i : (0<i<8)%nat ->
 drives (before (line i)) 1 (VExprBinOp VBinLOr (node 223828) (lead i)).
Proof. intro I. destruct i;[lia|]. do 7 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma reduct i : (1<i<8)%nat ->
 row_at cells 2 (219+i)%nat = Some (assignment (older i) 1 (earlier i)).
Proof. intro I. destruct i as [|[|i]];try lia. do 6 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prior i : (0<i<8)%nat ->
 exists b, ev d st (lead i)=value 1 (Z.b2z b) /\ (b=false -> forall j,(j<i)%nat -> offer st j=false).
Proof.
 intro I. destruct (Nat.eq_dec i 1) as [->|N].
 - exists (offer st 0%nat). split;[exact (offered _ _ H O ltac:(lia))|]. intros A j J. replace j with O by lia. exact A.
 - set (n:=Z.of_nat i).
   assert (R:0<n<8) by (unfold n;lia).
   assert (P:proper n (bits i)) by (split;[vm_compute;auto|cbn [bits offset size];lia]).
   destruct (good_tap _ _ H _ _ ltac:(exact (proj1 R)) P) as [X V].
   set (x:=pick st n (bits i)) in *.
   pose proof (join_value d st (8-n) n (RV.lit (8-n) 0) _ 0 _ ltac:(lia) ltac:(lia)
     ltac:(unfold ev,RV.lit;cbn [evalExpr];try rewrite Z.mod_0_l by (apply Z.pow_nonzero;lia);reflexivity) V) as J.
   rewrite (Done.joined (8-n) n 0 x ltac:(lia) ltac:(lia) ltac:(split;[lia|apply Z.pow_pos_nonneg;lia]) X),
      Z.mul_0_l,Z.add_0_l in J.
   replace (8-n+n) with 8 in J by lia.
   exists (negb (x=?0)). split.
   + unfold lead. rewrite (proj2 (Nat.eqb_neq _ _) N).
     apply (compute _ _ H _ _ _ _ _ _ (reduct i ltac:(lia))).
     unfold earlier,ev,RV.resize,RV.cast. unfold ev in J. cbn [evalExpr] in J |- *. fold n. rewrite J.
     change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^8)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
     assert (B:0<=x<2^8) by (split;[lia|exact (Z.lt_trans _ _ _ (proj2 X) (Z.pow_lt_mono_r 2 n 8 ltac:(lia) ltac:(lia) ltac:(lia)))]).
     rewrite (Z.mod_small _ _ B). destruct (x=?0);reflexivity.
   + rewrite negb_false_iff,Z.eqb_eq. intros A j K.
     change (StqWrite.cut (word st 235779) 0 n=0) in A.
     rewrite StqWrite.cut_zero in A by lia. unfold offer,RobSpan.fire.
     rewrite <- Z.mod_pow2_bits_low with (n:=n) by (unfold n;lia).
     now rewrite A,Z.bits_0.
Qed.
Lemma first i : RobEnqueue.active st i -> word st (id (ty (port i)))=7 ->
 Done.count st=0 /\ RobEnqueue.rank st i=0.
Proof.
 intros A K. pose proof (proj1 A) as I. rewrite (RobEnqueue.rank_value d st H _ A).
 pose proof (idle _ _ H _ A K) as V.
 pose proof (RobGrant.logical_not _ _ H 58664 32 479 _ _ ltac:(vm_compute;reflexivity)
    (RobGrant.nonempty _ _ H)) as X.
 pose proof (RobGrant.logical_not _ _ H 223828 94 794 _ _ ltac:(vm_compute;reflexivity) X) as Y.
 rewrite negb_involutive in Y.
 destruct (Nat.eq_dec i 0) as [->|N].
 - change (flag st 223828=false) in V. rewrite (ReadRoute.bit_value _ _ _ _ Y),negb_false_iff,Z.eqb_eq in V.
   exact (conj V eq_refl).
 - destruct (prior i ltac:(lia)) as (b&D&P).
   assert (B:PhysicalGuard.read d st (id (before (line i))) (negb (Done.count st=?0)||b)).
   { apply (compute _ _ H _ _ _ _ _ _ (gates i ltac:(lia))).
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in D. rewrite D.
     unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in Y. rewrite Y.
     destruct b,(Done.count st=?0);reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ B),orb_false_iff,negb_false_iff,Z.eqb_eq in V.
   split;[exact (proj1 V)|]. specialize (P (proj2 V)). clear - P.
   induction i;[reflexivity|]. cbn [tally]. rewrite P,IHi by (intros;first [lia|apply P;lia]). reflexivity.
Qed.
End Circuit.
End CsrPathSerialFirst.
