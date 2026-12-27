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
From Huma Require Import HumaDutSqCursor HumaDutStqUpdate HumaDutSqNextCert HumaDutStqDataForward HumaDutArbMarks HumaDutStqDataPath HumaDutRobDoneTally.
Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQLink HumaDutNpcNextGates HumaDutNpcNextExpect
 HumaDutNpcNextCarry HumaDutNpcNextTable HumaDutNpcNextPort HumaDutWbRobCommit HumaDutSqNextWb
 HumaDutSqNextFields HumaDutSqNextEntries HumaDutStqFastTypeQEdge HumaDutRobDoneProgress.
From Huma Require Import HumaDutStqFastTypeQPulse HumaDutStqFastTypeQValid HumaDutStqFastTypeScShift HumaDutSqNextWbPins.
Module StqFastTypeQVector.
Import StqFastTypeQPulse StqFastTypeQValid.
Definition one i:=nth i [(Pin 95711 406 650);(Pin 95712 440 572);(Pin 95713 465 214)] (Pin 0 0 0).
Definition shift i := VExprBinOp VBinShl (RV.cast 64 (RV.lit 1 1)) (VExprBinOp VBinMul (ref (slot i)) (RV.num 1)).
Lemma links i : (i<3)%nat ->
 drives (one i) 64 (shift i) /\ at_pin (one i) 64.
Proof. intro I. do 3 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma shifted i : (i<3)%nat ->
 word st (id (one i))=Z.shiftl 1 (target st i).
Proof.
 intro I. destruct (wired i I) as (_&_&_&_&D&_). destruct (links _ I) as [L M].
 destruct (StqWrite.full d st H _ 6 ltac:(lia) D) as [T X].
 apply (Stq.result _ _ H _ _ _ _ L). apply (compute _ _ H _ _ _ _ _ _ L).
 unfold ev,shift,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X. unfold ref,node in X. cbn [evalExpr] in X.
 unfold ref,node. cbn [evalExpr]. rewrite X. fold (target st i). fold (target st i) in T.
 assert (A:exists n,(n<64)%nat /\ target st i=Z.of_nat n) by (exists (Z.to_nat (target st i));lia).
 destruct A as [n [N ->]]. do 64 (destruct n;[reflexivity|]). lia.
Qed.
Lemma merge l a b x y :
 ReadZero.drives l 64 (VExprBinOp VBinBOr a b) ->
 good d st 64 a x -> good d st 64 b y ->
 word st (ReadZero.id l) = Z.lor x y.
Proof.
 intros D [R A] [S B].
 assert (T:rd d st (ReadZero.id l)=value 64 (Z.lor x y)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,B. rewrite A,B.
   change (value 64 (Z.land ((Z.lor (x mod 2^64 mod 2^64) (y mod 2^64 mod 2^64) mod 2^64) mod 2^64) (Z.ones 64))=
     value 64 (Z.lor x y)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ R),(Z.mod_small _ _ S) by lia.
   rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,(Z.mod_small _ _ R),(Z.mod_small _ _ S) by lia.
   reflexivity. }
 rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ D))) in T. unfold word. rewrite T. reflexivity.
Qed.
Lemma choose k p n e a b (c:bool) x y :
 row_at cells p n=Some (assignment k 64 (VExprCond e a b)) ->
 ev d st e=value 1 (Z.b2z c) -> good d st 64 a x -> good d st 64 b y ->
 word st k=if c then x else y.
Proof.
 intros D C [X A] [Y B].
 assert (T:rd d st k=value 64 (if c then x else y)).
 { apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|destruct c;assumption|].
   unfold ev. cbn [evalExpr]. unfold ev in C,A,B. rewrite C,A,B. destruct c;reflexivity. }
 rewrite (proj1 (typed d st H p n k 64 (ReadZero.width_of (ReadZero.L k p n) 64 _ D))) in T.
 unfold word. rewrite T. reflexivity.
Qed.
Definition addbit st i v:=if ready st i then Z.lor v (Z.shiftl 1 (target st i)) else v.
Definition collected st:=addbit st 2%nat (addbit st 1%nat (addbit st 0%nat 0)).
Definition vector st:=if flag st 95458 then Z.lor (collected st) (Z.shiftl 1 (word st 95459)) else collected st.
Lemma go : word st 282477=vector st.
Proof.
 assert (B:forall i,(i<3)%nat -> ev d st (tap_expr 1 (bus i))=value 1 (Z.b2z (ready st i))).
 { intros i I. destruct (wired _ I) as (_&_&_&_&_&_&V&_). exact (RobFlags.bit_at d st H _ V). }
 pose proof (choose 282480 412 5 (tap_expr 1 (bus 0%nat)) (ref (Pin 95711 406 650)) (RV.lit 64 0) _ _ 0 ltac:(vm_compute;reflexivity) (B 0%nat ltac:(lia)) (StqWrite.full d st H (Pin 95711 406 650) 64 ltac:(lia) ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as V0.
 pose proof (merge (ReadZero.L 232034 443 560) (ref (Pin 282480 412 5)) (ref (Pin 95712 440 572)) _ _ ltac:(vm_compute;reflexivity) (StqWrite.full d st H (Pin 282480 412 5) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 95712 440 572) 64 ltac:(lia) ltac:(vm_compute;auto))) as M1.
 pose proof (choose 282479 447 401 (tap_expr 1 (bus 1%nat)) (ref (Pin 232034 443 560)) (ref (Pin 282480 412 5)) _ _ _ ltac:(vm_compute;reflexivity) (B 1%nat ltac:(lia)) (StqWrite.full d st H (Pin 232034 443 560) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 282480 412 5) 64 ltac:(lia) ltac:(vm_compute;auto))) as V1.
 pose proof (merge (ReadZero.L 232035 467 500) (ref (Pin 282479 447 401)) (ref (Pin 95713 465 214)) _ _ ltac:(vm_compute;reflexivity) (StqWrite.full d st H (Pin 282479 447 401) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 95713 465 214) 64 ltac:(lia) ltac:(vm_compute;auto))) as M2.
 pose proof (choose 282478 471 51 (tap_expr 1 (bus 2%nat)) (ref (Pin 232035 467 500)) (ref (Pin 282479 447 401)) _ _ _ ltac:(vm_compute;reflexivity) (B 2%nat ltac:(lia)) (StqWrite.full d st H (Pin 232035 467 500) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 282479 447 401) 64 ltac:(lia) ltac:(vm_compute;auto))) as V2.
 pose proof (merge (ReadZero.L 232036 473 310) (ref (Pin 282478 471 51)) (ref (Pin 95720 406 645)) _ _ ltac:(vm_compute;reflexivity) (StqWrite.full d st H (Pin 282478 471 51) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 95720 406 645) 64 ltac:(lia) ltac:(vm_compute;auto))) as M3.
 pose proof (choose 282477 475 148 (node 95458) (ref (Pin 232036 473 310)) (ref (Pin 282478 471 51)) _ _ _ ltac:(vm_compute;reflexivity) (tap_bit d st H 95458 156 153 ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 232036 473 310) 64 ltac:(lia) ltac:(vm_compute;auto)) (StqWrite.full d st H (Pin 282478 471 51) 64 ltac:(lia) ltac:(vm_compute;auto))) as V3.
 cbn [Stq.id ReadZero.id] in M1,M2,M3,V0,V1,V2,V3.
 unfold vector,collected,addbit.
 rewrite V3,M3,V2,M2,V1,M1,V0,(StqFastTypeScShift.shifted _ _ H).
 unfold StqFastTypeScShift.target. rewrite Z.lor_0_l.
 pose proof (shifted 0%nat ltac:(lia)) as D0. pose proof (shifted 1%nat ltac:(lia)) as D1.
 pose proof (shifted 2%nat ltac:(lia)) as D2. change (id (one O)) with 95711 in D0.
 change (id (one 1%nat)) with 95712 in D1. change (id (one 2%nat)) with 95713 in D2.
 now rewrite D0,D1,D2.
Qed.
Lemma included i x q : 0<=q<64 -> ready st i=true -> target st i=q -> Z.testbit (addbit st i x) q=true.
Proof. intros Q R T. unfold addbit. rewrite R,T,Z.lor_spec,Z.shiftl_spec,Z.sub_diag by lia. now rewrite orb_true_r. Qed.
Lemma keep i x q : Z.testbit x q=true -> Z.testbit (addbit st i x) q=true.
Proof. intro T. unfold addbit. destruct (ready st i);[rewrite Z.lor_spec,T|];auto. Qed.
Theorem complete i n : (i<3)%nat -> enabled st i n -> SqNextWb.completed st (target st i)=true.
Proof.
 intros I [P _]. destruct (scheduled d st H i I P) as [R T].
 change ((bitSlice (word st 282477) (target st i) (target st i+1)=?1)=true).
 rewrite Reclaim.extract,go by lia.
 assert (W:Z.testbit (collected st) (target st i)=true).
 { unfold collected. destruct i as [|[|[|i]]];[apply keep;apply keep|apply keep| |lia];apply included;auto. }
 unfold vector. destruct (flag st 95458);[rewrite Z.lor_spec,W|];auto.
Qed.
End Net.
End StqFastTypeQVector.
