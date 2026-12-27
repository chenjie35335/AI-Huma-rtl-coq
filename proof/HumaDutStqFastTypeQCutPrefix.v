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
From Huma Require Import HumaDutStqFastTypeQCutMask HumaDutStqFastTypeQCutEncode HumaDutStqFastTypeQValid.
Module StqFastTypeQCutPrefix.
Import StqFastTypeScPrefix StqFastTypeScGrow ExLoadBits StqFastTypeQCutMask.
Definition pre (_:nat):=(ReadZero.L 117469 513 123).
Definition start_pin (_:nat):=(ReadZero.L 117450 503 608).
Definition neg (_:nat):=(ReadZero.L 117470 517 150).
Definition source j:=match j with O=>low (start_pin j) 128 64| S _=>op (start_pin j) end.
Definition request st j:=word st (id (start_pin j)).
Lemma facts j : (j<1)%nat ->
 atwidth (pre j) 64 /\
 drives (neg j) 64 (invert (RV.resize 64 (up (pre j) 64 1))) /\
 drives (selection j) 64 (both (source j) (op (neg j))).
Proof. intro J. do 1 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prefix j : (j<1)%nat -> span (request st j) 64 (word st (id (pre j))).
Proof.
 intro J. destruct j;[|lia].
 - pose proof (base (word st 117450)) as V0.
   pose proof (expand _ _ H _ (ReadZero.L 117450 503 608) 128 1 (ReadZero.L 117463 504 355) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V0) as V1.
   pose proof (expand _ _ H _ (ReadZero.L 117463 504 355) 64 2 (ReadZero.L 117464 504 722) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V1) as V2.
   pose proof (expand _ _ H _ (ReadZero.L 117464 504 722) 64 4 (ReadZero.L 117465 506 56) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V2) as V3.
   pose proof (expand _ _ H _ (ReadZero.L 117465 506 56) 64 8 (ReadZero.L 117466 508 680) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V3) as V4.
   pose proof (expand _ _ H _ (ReadZero.L 117466 508 680) 64 16 (ReadZero.L 117468 511 40) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V4) as V5.
   pose proof (expand _ _ H _ (ReadZero.L 117468 511 40) 64 32 (ReadZero.L 117469 513 123) ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity) V5) as V6.
   exact V6.
Qed.
Lemma raw_value j : (j<1)%nat -> models d st 64 (source j) (test (request st j mod 2^64)).
Proof.
 intro J. destruct j;[|lia].
 - exact (from_good _ _ _ _ _ (least _ _ H (start_pin 0) 128 64 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia))).
Qed.
Lemma picked j i : (j<1)%nat -> 0<=i<64 ->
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
Lemma first x z : span x 64 z -> Z.testbit z 63=true ->
 exists n, 0<=n<64 /\ Z.testbit x n=true /\
  (forall k,0<=k<n -> Z.testbit x k=false) /\
  forall i,0<=i<64 -> Z.testbit (single x z) i=(i=?n).
Proof.
 intros A T.
 assert (E:forall i,0<=i<64 -> Z.testbit z i=true ->
   exists n, 0<=n<=i /\ Z.testbit x n=true /\
    forall k,0<=k<n -> Z.testbit x k=false).
 { intros i I. assert (R:i=Z.of_nat (Z.to_nat i)) by lia.
   rewrite R in I |- *. clear R. induction (Z.to_nat i) as [|i0 IH].
   - intro U. apply A in U as [k [K [_ B]]];[|lia]. exists k;repeat split;try lia;try assumption.

   - rewrite Nat2Z.inj_succ in I |- *. intro U.
     destruct (Z.testbit z (Z.of_nat i0)) eqn:HX.
     + destruct (IH ltac:(lia) eq_refl) as [n [N P]]. exists n. split;[lia|assumption].
     + apply A in U as [k [K [_ B]]];[|lia]. exists k. split;[exact K|]. split;[exact B|].
       intros m M. destruct (Z.testbit x m) eqn:J;[|reflexivity].
       assert (Z.testbit z (Z.of_nat i0)=true) by (apply A;[lia|];exists m;repeat split;try lia;auto). congruence. }
 destruct (E 63 ltac:(lia) T) as [n [N [B D]]]. exists n. split;[lia|]. split;[exact B|]. split;[exact D|].
 intros i I. unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.mod_pow2_bits_low,Z.lnot_spec by lia.
 apply eq_true_iff_eq. rewrite andb_true_iff,negb_true_iff,<- not_true_iff_false,shifted,Z.eqb_eq by lia.
 split.
 - intros [Y P]. destruct (Z_lt_ge_dec i n);[rewrite D in Y by lia;discriminate|].
   destruct (Z.eq_dec i n);[assumption|]. exfalso. apply P;split;[lia|]. apply A;[lia|]. exists n;repeat split;try lia;auto.
 - intros ->. split;[exact B|]. intros [K U]. apply A in U as [m [M [_ V]]];[|lia].
   rewrite D in V by lia. discriminate.
Qed.
Theorem selected : Z.testbit (word st 117469) 63=true ->
 let x:=word st 117541 in 0<=x<64 /\ Z.testbit (word st 117450) x=true /\
  forall k,0<=k<x -> Z.testbit (word st 117450) k=false.
Proof.
 intro T. destruct (first _ _ (prefix O ltac:(lia)) T) as [n [X [W [D P]]]].
 pose proof (StqFastTypeQCutEncode.encoded O ltac:(lia) _ _ H n X
   (fun i I=>eq_trans (picked O i ltac:(lia) I) (P i I))) as Y.
 change (word st 117541=n) in Y. cbv zeta. rewrite Y. exact (conj X (conj W D)).
Qed.
Theorem any : Z.testbit (word st 117469) 63=true <-> exists k,0<=k<64 /\ Z.testbit (word st 117450) k=true.
Proof.
 split.
 - intro T. destruct (selected T) as [X [A _]]. eauto.
 - intros [k [K X]]. apply (prefix O ltac:(lia) 63 ltac:(lia)). exists k. split;[lia|]. split;[lia|exact X].
Qed.
End Logic.
End StqFastTypeQCutPrefix.
