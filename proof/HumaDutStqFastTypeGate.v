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
From Huma Require Import HumaDutStqFastTypeTree.
Module StqFastTypeGate.
Import StqFastTypeTree.
Definition code st q := pick st 7 (t q 43 11).
Lemma union a b : neutral a=true -> neutral b=true -> neutral (Z.lor a b)=true.
Proof.
 unfold neutral. rewrite !Z.lor_spec,!orb_true_iff,!andb_true_iff,!negb_true_iff,orb_false_iff,!orb_true_iff.
 tauto.
Qed.
Lemma lower a c : special c=true -> primary a=false -> eligible a c=false.
Proof. intros X Y. destruct a;try reflexivity. cbn [eligible]. apply Z.eqb_neq. intro E. subst. cbn [primary] in Y. congruence. Qed.
Lemma blocked a c : special c=false -> primary a=true -> eligible a c=false.
Proof. intros X Y. destruct a;try reflexivity. cbn [eligible]. apply Z.eqb_neq. intro E. subst. cbn [primary] in Y. congruence. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:link.
Hypothesis Q:atwidth q 43.
Local Notation B := (PhysicalGuard.read d st).
Lemma control_value g : control (row_at cells) q g ->
 exists b, B (id (pin g)) b /\
  (special (code st q) = true -> sealed g=true -> b=eligible g (code st q)) /\
  (special (code st q) = false -> primary g=true -> b=false).
Proof.
 induction g as [l|l r|l c|l a A r];cbn [control sealed pin eligible primary].
 - intro T. exists (flag st (id l)). split;[exact (tap_bit _ _ H _ _ _ T)|split;intros;discriminate].
 - intros [R D]. exists false. split;[|auto].
   exact (TrapLogic.band _ _ H _ _ _ _ _ false _ D eq_refl (tap_bit _ _ H _ _ _ R)).
 - intros [C D]. exists (code st q =? c). split;[|split;[auto|apply (blocked (Compare l c))]].
   rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in C.
   assert (P:proper 7 (t q 43 11)) by (split;[exact Q|cbn [t offset size];lia]).
   destruct (good_tap d st H 7 _ ltac:(lia) P) as [V E].
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((code st q mod 2^7) =? (c mod 2^7)) mod 2) mod 2) 1)
           = value 1 (Z.b2z (code st q =? c))).
   fold (code st q) in V. rewrite (Z.mod_small _ _ V), (Z.mod_small c (2^7) ltac:(lia)).
   destruct (code st q =? c);reflexivity.
 - intros (K & T & R & D). destruct (A T) as (a0 & X & Y & _).
   destruct (good_tap d st H 1 r ltac:(lia) R) as [V E].
   destruct (bool1 _ V) as [b F]. rewrite F in E.
   exists (a0 && b). split;[exact (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X E)|].
   split;[intros N S;now rewrite (Y N S),(lower _ _ N K)|intros;discriminate].
Qed.
End Circuit.
End StqFastTypeGate.
