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
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickEncode HumaDutStqFastTypeQValid.
From Huma Require Import HumaDutResultCheck HumaDutNpcBankCheck.
Module NpcDeepLdPickPrefix.
Import StqFastTypeScPrefix StqFastTypeScGrow ExLoadBits NpcDeepLdPickMask.
Definition pre i:=nth i [(L 95127 130 1130);(L 95205 193 227);(L 95283 266 155);(L 95360 287 129)] (L 0 0 0).
Definition start_pin i:=nth i [(L 94451 108 234);(L 95198 160 240);(L 95276 217 52);(L 95354 269 621)] (L 0 0 0).
Definition neg i:=nth i [(L 95128 133 392);(L 95206 195 286);(L 95284 267 697);(L 95361 288 232)] (L 0 0 0).
Definition source j:=op (start_pin j).
Definition request st j:=word st (id (start_pin j)).
Lemma facts j : (j<4)%nat ->
 atwidth (pre j) 64 /\
 drives (neg j) 64 (invert (RV.resize 64 (up (pre j) 64 1))) /\
 drives (selection j) 64 (both (source j) (op (neg j))).
Proof. intro J. do 4 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition table j:=nth j [[(L 95121 114 856);(L 95122 118 398);(L 95123 121 382);(L 95124 124 181);(L 95125 129 706);(L 95127 130 1130)];[(L 95199 161 363);(L 95200 162 291);(L 95202 167 14);(L 95203 190 23);(L 95204 191 1);(L 95205 193 227)];[(L 95278 221 573);(L 95279 246 11);(L 95280 247 342);(L 95281 250 374);(L 95282 251 320);(L 95283 266 155)];[(L 95355 270 451);(L 95356 277 121);(L 95357 278 684);(L 95358 279 541);(L 95359 286 60);(L 95360 287 129)]] [].
Definition used:=[108;114;118;121;124;129;130;160;161;162;167;190;191;193;217;221;246;247;250;251;266;269;270;277;278;279;286;287]%nat.

Definition bitmap:=map (fun n=>existsb (Nat.eqb n) used) (seq 0 300).
Fixpoint testrow f w l xs last:= match xs with
 | []=> (w=?64) && (id l=?id last)
 | k::ys=> (0<?w) && (w<?64) && NpcBankCheck.drive f k 64 (stage l 64 w) &&
    testrow f (w+w) k ys last end.
Lemma checked : let f:=ResultCheck.cache bitmap in
 forallb (fun j=>NpcBankCheck.widthb f (start_pin j) 64 &&
    testrow f 1 (start_pin j) (table j) (pre j)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma run xs w l last x: testrow (ResultCheck.cache bitmap) w l xs last=true ->
 atwidth l 64 -> span x w (word st (id l)) -> span x 64 (word st (id last)).
Proof.
 revert w l. induction xs as [|k ys IH];intros w l T W A;cbn [testrow] in T.
 - rewrite andb_true_iff,!Z.eqb_eq in T. destruct T as [U V]. now rewrite U,V in A.
 - destruct (andb_prop _ _ T) as [Z0 R]. destruct (andb_prop _ _ Z0) as [V D].
   rewrite andb_true_iff,!Z.ltb_lt in V. apply NpcBankCheck.drive_ok in D.
   exact (IH (w+w) k R (width_of _ _ _ D) (expand _ _ H _ _ _ _ _ W V ltac:(lia) D A)).
Qed.
Lemma prefix j : (j<4)%nat -> span (request st j) 64 (word st (id (pre j))).
Proof.
 intro J. destruct (andb_prop _ _ (proj1 (forallb_forall _ _) checked j ltac:(apply in_seq;lia))) as [W T].
 exact (run (table j) 1 (start_pin j) (pre j) (request st j) T (NpcBankCheck.width_ok _ _ _ W) (base _)).
Qed.
Lemma raw_value j : (j<4)%nat -> models d st 64 (source j) (test (request st j mod 2^64)).
Proof.
 intro J.
 assert (Y:atwidth (start_pin j) 64) by (do 4 (destruct j;[vm_compute;auto|]);lia).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ Y) as V.
 unfold request. rewrite (Z.mod_small _ _ (proj1 V)). exact (from_good d st 64 (op (start_pin j)) _ V).
Qed.
Lemma picked j i : (j<4)%nat -> 0<=i<64 ->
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
Theorem scheduled j : (j<4)%nat -> Z.testbit (word st (id (pre j))) 63=true ->
 let x:=word st (id (encoder j)) in 0<=x<64 /\ Z.testbit (request st j) x=true.
Proof.
 intros J R. destruct (earliest _ _ (prefix j J) R) as [x [X [W P]]].
 cbv zeta. rewrite (NpcDeepLdPickEncode.encoded j J _ _ H x X (fun i I=>eq_trans (picked j i J I) (P i I))). auto.
Qed.
End Logic.
End NpcDeepLdPickPrefix.
