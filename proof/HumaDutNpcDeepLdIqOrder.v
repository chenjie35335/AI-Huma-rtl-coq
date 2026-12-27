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
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutGprIqMask HumaDutArbGate
 HumaDutMatchFtqLogic HumaDutMatchFtqEdge HumaDutReclaim HumaDutNpcDeepLdIqExclusive.
Module NpcDeepLdIqOrder.
Import NpcDeepLdIqLayout GprIqMask MatchFtqBus NpcDeepLdIqExclusive.
Section Selection.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Local Notation G:=(good d st 64).
Lemma get a : at_link a 64 -> G (op a) (val a).
Proof. intro L. exact (PhysicalPc.get _ _ H _ _ _ _ L). Qed.
Lemma and_gate a b c x y :
 drives c (amp a b) -> G (op a) x -> G (op b) y ->
 G (op c) (Z.land x y).
Proof. intros C A B. exact (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
 (clear_bits _ _ 64 ltac:(lia) _ _ _ _ A B)). Qed.
Definition bits a:=if flag st (id a) then 2^64-1 else 0.
Lemma sent j : (j<6)%nat ->
 G (op (pin j)) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j))).
Proof.
 intro J. destruct (ports j J) as (F & M & V & A & B).
 pose proof (and_gate _ _ _ _ _ A (get _ F) (get _ M)) as X.
 pose proof (ArbGate.expand d st (op (valid j)) _ (tap_bit _ _ H _ _ _ V)) as Y.
 assert (Q:G (spread (valid j)) (bits (valid j))).
 { pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) Y Y) as R.
   unfold bits. destruct (flag st (id (valid j)));split;try lia;exact R. }
 exact (wiring _ _ H _ _ _ _ _ _ B ltac:(lia) (clear_bits _ _ 64 ltac:(lia) _ _ _ _ X Q)).
Qed.
Lemma next j : (j<5)%nat ->
 val (free (S j))=Z.land (val (free j)) (2^64-1-val (pin j)).
Proof.
 intro J. destruct (steps j J) as [A B]. pose proof (sent j ltac:(lia)) as V.
 pose proof (same _ _ _ _ _ V) as E. unfold val at 3. rewrite E.
 destruct V as [W X].
 assert (T:G (RV.resize 64 (op (pin j))) (Z.land (Z.land (val (free j)) (val (mask j))) (bits (valid j)))).
 { split;[exact W|]. exact (Pack.resize_same d st 64 _ _ ltac:(lia) W X). }
 pose proof (wiring _ _ H _ _ _ _ _ _ A ltac:(lia) (invert d st 64 _ _ T)) as R.
 exact (same _ _ _ _ _ (and_gate _ _ _ _ _ B (get _ (proj1 (ports j ltac:(lia)))) R)).
Qed.
Definition marked a i:=Z.testbit (val a) (Z.of_nat i).
Lemma before j i : (j<6)%nat -> marked (pin j) i=true -> marked (free j) i=true.
Proof.
 intro J. unfold marked,val. rewrite (same _ _ _ _ _ (sent j J)),!Z.land_spec.
 intros E. apply andb_true_iff in E as [E _]. exact (proj1 (proj1 (andb_true_iff _ _) E)).
Qed.
Lemma after j i : (j<5)%nat -> (i<64)%nat ->
 marked (free (S j)) i=marked (free j) i && negb (marked (pin j) i).
Proof.
 intros J I. unfold marked. rewrite next,Z.land_spec,MatchFtqEdge.invert_bit by lia. reflexivity.
Qed.
Lemma exclude p q i : (i<64)%nat -> (p<q<6)%nat ->
 marked (pin p) i=true -> marked (free q) i=false.
Proof.
 intros I B A. induction q as [|q IH];[lia|]. rewrite after by lia.
 destruct (Nat.eq_dec q p) as [->|N].
 - rewrite A,andb_false_r. reflexivity.
 - rewrite IH by lia. reflexivity.
Qed.
Lemma selected i p : (i<64)%nat -> (p<6)%nat -> pick st 1 (put i p)=1 ->
 owner st (put i) 6 p.
Proof.
 intros I P A. split;[exact P|]. intros j J.
 change (bitSlice (val (pin p)) (Z.of_nat i) (Z.of_nat i+1)=1) in A.
 change (bitSlice (val (pin j)) (Z.of_nat i) (Z.of_nat i+1)=Z.b2z (Nat.eqb p j)).
 destruct (Nat.eqb_spec p j) as [<-|D];[exact A|].
 apply Z.eqb_eq in A. rewrite Reclaim.extract in A by lia.
 pose proof (bitSlice_bounds (Z.of_nat i) (Z.of_nat i+1) (val (pin j))) as U.
 replace (Z.max 0 (Z.of_nat i+1-Z.of_nat i)) with 1 in U by lia.
 destruct (Z.eqb_spec (bitSlice (val (pin j)) (Z.of_nat i) (Z.of_nat i+1)) 1) as [E|E];[|cbn [Z.b2z];lia].
 apply Z.eqb_eq in E. rewrite Reclaim.extract in E by lia.
 destruct (Nat.lt_ge_cases p j).
 - pose proof (exclude p j i I ltac:(lia) A). pose proof (before j i J E). congruence.
 - pose proof (exclude j p i I ltac:(lia) E). pose proof (before p i P A). congruence.
Qed.
End Selection.
End NpcDeepLdIqOrder.
