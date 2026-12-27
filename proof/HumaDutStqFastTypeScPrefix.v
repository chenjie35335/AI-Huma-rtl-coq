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
Module StqFastTypeScPrefix.
Definition span x w z := forall i,0<=i<64 ->
 Z.testbit z i=true <-> exists k, 0<=k<=i /\ i<k+w /\ Z.testbit x k=true.
Definition raised z w := parts z 0 (64-w) w.
Definition grow z w := Z.lor (z mod 2^64) (raised z w) mod 2^64.
Lemma shifted z i w : 0<w<64 -> 0<=i<64 ->
 (Z.testbit (raised z w) i=true <-> w<=i /\ Z.testbit z (i-w)=true).
Proof.
 intros W I. unfold raised,parts. rewrite Z.mod_0_l,Z.lor_0_r by (apply Z.pow_nonzero;lia).
 destruct (Z_lt_ge_dec i w).
 - rewrite Z.shiftl_spec_low by lia. split;[discriminate|lia].
 - rewrite Z.shiftl_spec,Z.mod_pow2_bits_low by lia. intuition lia.
Qed.
Lemma base x : span x 1 x.
Proof.
 intros i I. split;[intro T;exists i;repeat split;try lia;auto|]. intros [k [K [D V]]]. replace i with k by lia. exact V.
Qed.
Lemma double x z w : 0<w<64 -> span x w z -> span x (w+w) (grow z w).
Proof.
 intros W A i I. unfold grow. rewrite Z.mod_pow2_bits_low,Z.lor_spec,Z.mod_pow2_bits_low by lia.
 rewrite orb_true_iff,shifted,(A i I) by lia. split.
 - intros [[k [K [B T]]]|[J U]];[exists k;repeat split;try lia;auto|].
   apply A in U as [k [K [B T]]] ;[exists k;repeat split;try lia;auto|lia].
 - intros [k [K [B T]]]. destruct (Z_lt_ge_dec i (k+w)).
   + left. exists k;auto.
   + right. split;[lia|]. apply A;[lia|]. exists k;repeat split;try lia;auto.
Qed.
Definition single x z := Z.land (x mod 2^64) (Z.lnot (raised z 1)) mod 2^64.
Lemma earliest x z : span x 64 z -> Z.testbit z 63=true ->
 exists n, 0<=n<64 /\ Z.testbit x n=true /\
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
     destruct (Z.testbit z (Z.of_nat i0)) eqn:H.
     + destruct (IH ltac:(lia) eq_refl) as [n [N P]]. exists n. split;[lia|assumption].
     + apply A in U as [k [K [_ B]]];[|lia]. exists k. split;[exact K|]. split;[exact B|].
       intros m M. destruct (Z.testbit x m) eqn:J;[|reflexivity].
       assert (Z.testbit z (Z.of_nat i0)=true) by (apply A;[lia|];exists m;repeat split;try lia;auto). congruence. }
 destruct (E 63 ltac:(lia) T) as [n [N [B D]]]. exists n. split;[lia|]. split;[exact B|].
 intros i I. unfold single. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.mod_pow2_bits_low,Z.lnot_spec by lia.
 apply eq_true_iff_eq. rewrite andb_true_iff,negb_true_iff,<- not_true_iff_false,shifted,Z.eqb_eq by lia.
 split.
 - intros [Y P]. destruct (Z_lt_ge_dec i n);[rewrite D in Y by lia;discriminate|].
   destruct (Z.eq_dec i n);[assumption|]. exfalso. apply P;split;[lia|]. apply A;[lia|]. exists n;repeat split;try lia;auto.
 - intros ->. split;[exact B|]. intros [K U]. apply A in U as [m [M [_ V]]];[|lia].
   rewrite D in V by lia. discriminate.
Qed.
End StqFastTypeScPrefix.
