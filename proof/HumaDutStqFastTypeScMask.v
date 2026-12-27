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
Module StqFastTypeScMask.
Definition selected := ReadZero.L 94795 157 204.
Inductive pattern := Zero (w:Z) | Probe | Join (u v:pattern).
Fixpoint width p := match p with Zero w=>w | Probe=>1 | Join u v=>width u+width v end.
Fixpoint valid p := match p with Zero w=>0<w | Probe=>True
 | Join u v=>valid u /\ valid v /\ 0<width u /\ 0<width v<2^32 end.
Fixpoint expr p i := match p with
 | Zero w=>RV.lit w 0 | Probe=>tap_expr 1 (t selected 64 i)
 | Join u v=>join (width u+width v) (width v) (expr u i) (expr v i) end.
Fixpoint num p (b:bool) := match p with Zero _=>0 | Probe=>Z.b2z b
 | Join u v=>parts (num u b) (num v b) (width u) (width v) end.
Definition certified i p := valid p /\ width p=6 /\ num p true=i /\ num p false=0.
Definition chosen st i := Z.testbit (word st (id selected)) i.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read i p : valid p -> 0<=i<64 ->
 good d st (width p) (expr p i) (num p (chosen st i)).
Proof.
 induction p as [n| |a A b B];cbn [valid width expr num];intros V I.
 - split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
 - pose proof (RobFlags.bit_at d st H (t selected 64 i)
      ltac:(split;[vm_compute;auto|cbn [t offset size];lia])) as F.
   change (ev d st (tap_expr 1 (t selected 64 i))=value 1
     (Z.b2z (bitSlice (word st (id selected)) i (i+1)=?1))) in F.
   rewrite Reclaim.extract in F by lia. split;[destruct (chosen _ _);cbn;lia|exact F].
 - destruct V as (P & Q & R & S). exact (LoadAddress.combine _ _ _ _ _ _ _ _ R S (A P I) (B Q I)).
Qed.
Definition mask st i := if chosen st i then i else 0.
Lemma piece i p : certified i p -> 0<=i<64 ->
 good d st 6 (expr p i) (mask st i).
Proof.
 intros (V & W & X & Y) I. pose proof (read i p V I) as R. rewrite W in R.
 unfold mask. destruct (chosen st i);[now rewrite X in R|now rewrite Y in R].
Qed.
Lemma merge l a b x y :
 drives l 6 (VExprBinOp VBinBOr a b) ->
 good d st 6 a x -> good d st 6 b y ->
 word st (id l) = Z.lor x y.
Proof.
 intros D [R A] [S B].
 assert (T:rd d st (id l)=value 6 (Z.lor x y)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
   change (value 6 (Z.land ((Z.lor (x mod 2^6 mod 2^6) (y mod 2^6 mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=
     value 6 (Z.lor x y)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ R),(Z.mod_small _ _ S) by lia.
   rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,(Z.mod_small _ _ R),(Z.mod_small _ _ S) by lia.
   reflexivity. }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ D))) in T. unfold word. rewrite T. reflexivity.
Qed.
End Circuit.
End StqFastTypeScMask.
