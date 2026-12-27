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
From Huma Require Import HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay.
Module NpcDeepLdIqPop.
Import ReadZero MatchFtqBus NpcDeepLdIqGrant.
Definition out l:=nth l [L 22798 505 179;L 22638 505 145;L 22479 505 111;L 22321 505 77] (L 0 0 0).
Definition hit l:=NpcDeepLdIqOneHot.out l.
Definition key l:=b (lane l).
Definition term st l:=Z.land (word st (id (hit l))) (if flag st (id (key l)) then 2^64-1 else 0).
Definition amp l:=drives (out l) 64 (VExprBinOp VBinBAnd (op (hit l)) (NpcDeepLdIqExclusive.spread (key l))).
Lemma valid l : (l<4)%nat -> amp l.
Proof. intro L0. do 4 (destruct l;[vm_compute;reflexivity|]);lia. Qed.
Definition linkor x y z:=drives z 64 (VExprBinOp VBinBOr (op x) (op y)).
Definition o2:=L 22799 508 116.
Definition o1:=L 22800 510 771.
Lemma combined:linkor (out 3%nat) (out 2%nat) o2 /\ linkor o2 (out 1%nat) o1 /\ linkor o1 (out 0%nat) NpcDeepLdIqStay.gone.
Proof. vm_compute;repeat split. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma enabled l: (l<4)%nat -> flag st (id (emit l))=true -> flag st (id (key l))=true.
Proof.
 intro L0. destruct (cert l L0) as (_&_&_&_&_&_&B&K&C&U&F&W&T).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ K)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ B))) as C0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F C0 (tap_bit _ _ H _ _ _ U)) as F0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T F0 (tap_bit _ _ H _ _ _ W)) as T0.
 rewrite (ReadRoute.bit_value _ _ _ _ T0),!andb_true_iff. intros [[[_ X] _] _]. exact X.
Qed.
Lemma out_gate l:(l<4)%nat -> good d st 64 (op (out l)) (term st l).
Proof.
 intro L0. destruct (cert l L0) as (_&_&_&_&_&_&B&_).
 destruct (NpcDeepLdIqOneHot.cert l L0) as (_&_&_&X).
 pose proof (ArbGate.expand d st (op (key l)) _ (tap_bit _ _ H _ _ _ (width_of _ _ _ B))) as Y.
 assert (Q:good d st 64 (NpcDeepLdIqExclusive.spread (key l)) (if flag st (id (key l)) then 2^64-1 else 0)).
 { pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) Y Y) as R.
   unfold key. destruct (flag st (id (b (lane l))));split;try lia;exact R. }
 exact (wiring _ _ H _ _ _ _ _ _ (valid _ L0) ltac:(lia)
  (clear_bits d st 64 ltac:(lia) (op (hit l)) _ _ _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ X)) Q)).
Qed.
Lemma path:word st 22802=Z.lor (Z.lor (Z.lor (term st 3%nat) (term st 2%nat)) (term st 1%nat)) (term st O).
Proof.
 destruct combined as (X&Y&Z0).
 pose proof (wiring _ _ H _ _ _ _ _ _ X ltac:(lia) (set_bits _ _ 64 ltac:(lia) _ _ _ _ (out_gate 3%nat ltac:(lia)) (out_gate 2%nat ltac:(lia)))) as A.
 pose proof (wiring _ _ H _ _ _ _ _ _ Y ltac:(lia) (set_bits _ _ 64 ltac:(lia) _ _ _ _ A (out_gate 1%nat ltac:(lia)))) as C.
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ Z0 ltac:(lia) (set_bits _ _ 64 ltac:(lia) _ _ _ _ C (out_gate O ltac:(lia))))).
Qed.
Theorem consumed l i:(l<4)%nat -> (i<64)%nat -> flag st (id (emit l))=true ->
 pick st 1 (NpcDeepLdIqLayout.take l i)=1 -> NpcDeepLdIqStay.pop st i=true.
Proof.
 intros L0 I F S. change (bitSlice (word st (id (hit l))) (Z.of_nat i) (Z.of_nat i+1)=1) in S.
 apply Z.eqb_eq in S. rewrite Reclaim.extract in S by lia.
 assert (A:Z.testbit (term st l) (Z.of_nat i)=true).
 { unfold term. rewrite Z.land_spec,S,(enabled _ L0 F). change (Z.testbit (Z.ones 64) (Z.of_nat i)=true). apply Z.ones_spec_low;lia. }
 unfold NpcDeepLdIqStay.pop. rewrite path,!Z.lor_spec,!orb_true_iff.
 do 4 (destruct l;[auto|]);lia.
Qed.
End Run.
End NpcDeepLdIqPop.
