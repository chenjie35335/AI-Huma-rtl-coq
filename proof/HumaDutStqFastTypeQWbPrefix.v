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
From Huma Require Import HumaDutExLoadBits HumaDutStqFastTypeScMask HumaDutStqFastTypeScEncoder
 HumaDutStqFastTypeScPrefix HumaDutStqFastTypeScGrow HumaDutStqFastTypeScShift.
From Huma Require Import HumaDutStqFastTypeQWbMask HumaDutStqFastTypeQWbEncode HumaDutStqFastTypeQValid.
Module StqFastTypeQWbPrefix.
Import StqFastTypeScPrefix StqFastTypeScGrow ExLoadBits StqFastTypeQWbMask.
Definition pre i:=nth i [(ReadZero.L 94868 133 467);(ReadZero.L 94945 196 20);(ReadZero.L 95024 267 712)] (ReadZero.L 0 0 0).
Definition start_pin i:=nth i [(ReadZero.L 94786 115 0);(ReadZero.L 94939 161 436);(ReadZero.L 95017 221 655)] (ReadZero.L 0 0 0).
Definition neg i:=nth i [(ReadZero.L 94869 156 154);(ReadZero.L 94946 197 59);(ReadZero.L 95025 268 138)] (ReadZero.L 0 0 0).
Definition source j:=match j with O=>low (start_pin j) 128 64| S _=>op (start_pin j) end.
Definition request st j:=word st (id (start_pin j)).
Lemma facts j : (j<3)%nat ->
 atwidth (pre j) 64 /\
 drives (neg j) 64 (invert (RV.resize 64 (up (pre j) 64 1))) /\
 drives (selection j) 64 (both (source j) (op (neg j))).
Proof. intro J. do 3 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prefix j : (j<3)%nat -> span (request st j) 64 (word st (id (pre j))).
Proof.
 intro J. destruct j as [|[|[|j]]];[| | |lia].
 - pose proof (base (word st 94786)) as V0.
   pose proof (expand _ _ H _ (ReadZero.L 94786 115 0) 128 1 (ReadZero.L 94863 119 172) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
   pose proof (expand _ _ H _ (ReadZero.L 94863 119 172) 64 2 (ReadZero.L 94864 122 148) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
   pose proof (expand _ _ H _ (ReadZero.L 94864 122 148) 64 4 (ReadZero.L 94865 124 263) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
   pose proof (expand _ _ H _ (ReadZero.L 94865 124 263) 64 8 (ReadZero.L 94866 129 789) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
   pose proof (expand _ _ H _ (ReadZero.L 94866 129 789) 64 16 (ReadZero.L 94867 131 52) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
   pose proof (expand _ _ H _ (ReadZero.L 94867 131 52) 64 32 (ReadZero.L 94868 133 467) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V5) as V6.
   exact V6.
 - pose proof (base (word st 94939)) as V0.
   pose proof (expand _ _ H _ (ReadZero.L 94939 161 436) 64 1 (ReadZero.L 94940 162 365) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
   pose proof (expand _ _ H _ (ReadZero.L 94940 162 365) 64 2 (ReadZero.L 94941 167 87) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
   pose proof (expand _ _ H _ (ReadZero.L 94941 167 87) 64 4 (ReadZero.L 94942 190 100) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
   pose proof (expand _ _ H _ (ReadZero.L 94942 190 100) 64 8 (ReadZero.L 94943 191 78) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
   pose proof (expand _ _ H _ (ReadZero.L 94943 191 78) 64 16 (ReadZero.L 94944 193 300) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
   pose proof (expand _ _ H _ (ReadZero.L 94944 193 300) 64 32 (ReadZero.L 94945 196 20) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V5) as V6.
   exact V6.
 - pose proof (base (word st 95017)) as V0.
   pose proof (expand _ _ H _ (ReadZero.L 95017 221 655) 64 1 (ReadZero.L 95018 246 89) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
   pose proof (expand _ _ H _ (ReadZero.L 95018 246 89) 64 2 (ReadZero.L 95019 247 356) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
   pose proof (expand _ _ H _ (ReadZero.L 95019 247 356) 64 4 (ReadZero.L 95021 250 388) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
   pose proof (expand _ _ H _ (ReadZero.L 95021 250 388) 64 8 (ReadZero.L 95022 251 334) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
   pose proof (expand _ _ H _ (ReadZero.L 95022 251 334) 64 16 (ReadZero.L 95023 266 169) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
   pose proof (expand _ _ H _ (ReadZero.L 95023 266 169) 64 32 (ReadZero.L 95024 267 712) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V5) as V6.
   exact V6.
Qed.
Lemma raw_value j : (j<3)%nat -> models d st 64 (source j) (test (request st j mod 2^64)).
Proof.
 intro J. destruct j as [|[|[|j]]];[| | |lia].
 - exact (from_good _ _ _ _ _ (least _ _ H (start_pin 0) 128 64 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia))).
 - pose proof (PhysicalPc.get _ _ H 94939 64 161 436 ltac:(vm_compute;auto)) as V.
   change (request st 1%nat) with (word st 94939). rewrite (Z.mod_small _ _ (proj1 V)). exact (from_good d st 64 (node 94939) _ V).
 - pose proof (PhysicalPc.get _ _ H 95017 64 221 655 ltac:(vm_compute;auto)) as V.
   change (request st 2%nat) with (word st 95017). rewrite (Z.mod_small _ _ (proj1 V)). exact (from_good d st 64 (node 95017) _ V).
Qed.
Lemma picked j i : (j<3)%nat -> 0<=i<64 ->
 chosen j st i = Z.testbit (single (request st j) (word st (id (pre j)))) i.
Proof.
 intros J I. destruct (facts j J) as [W [D M]].
 pose proof (rising d st H (pre j) 64 1 W ltac:(lia) ltac:(lia)) as U.
 pose proof (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st _ _ _ U))) as A.
 pose proof (drive d st H (neg j) 64 _ _ ltac:(lia) D A) as B.
 pose proof (referenced d st H (neg j) 64 _ (width_of _ _ _ D) B) as C.
 pose proof (drive d st H (selection j) 64 _ _ ltac:(lia) M
   (conjunction d st _ _ _ _ _ (raw_value j J) C) i I) as F.
 unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec by lia. exact F.
Qed.
Lemma active j : (j<3)%nat -> StqFastTypeQValid.ready st j=true -> Z.testbit (word st (id (pre j))) 63=true.
Proof.
 intro J. rewrite <-Reclaim.extract by lia. do 3 (destruct j;[intro X;exact X|]);lia.
Qed.
Theorem scheduled j : (j<3)%nat -> StqFastTypeQValid.ready st j=true ->
 let x:=word st (id (encoder j)) in 0<=x<64 /\ Z.testbit (request st j) x=true.
Proof.
 intros J R. destruct (earliest _ _ (prefix j J) (active j J R)) as [x [X [W P]]].
 cbv zeta. rewrite (StqFastTypeQWbEncode.encoded j J _ _ H x X (fun i I=>eq_trans (picked j i J I) (P i I))). auto.
Qed.
End Logic.
End StqFastTypeQWbPrefix.
