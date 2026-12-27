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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate.
From Huma Require Import HumaDutStqFastTypePins.

From Huma Require Import HumaDutNpcDeepVector.
From Huma Require Import HumaDutGprLastImmPins.
From Huma Require Import HumaDutCsrPathClass HumaDutCsrPathMark.
From Huma Require Import HumaDutPipelineSfenceVector.
From Huma Require Import HumaDutPipelineSfencePins HumaDutFenceNextFetch.
Module PipelineSfenceGates.
Import StqFastTypeTree StqFastTypeGate PipelineSfenceVector PipelineSfencePins MatchExtract.
Lemma fields x : FenceFetch.sf_key x=0x12000073 ->
 bitSlice x 0 15=115 /\ bitSlice x 25 32=9.
Proof.
 unfold FenceFetch.sf_key. intro E. pose proof E as J.
 apply (f_equal (fun z => z mod 2^15)) in J. cbn beta in J.
 rewrite <- Z.land_ones, Z.land_lor_distr_l, !Z.land_ones, Z.shiftl_mul_pow2 in J by lia.
 rewrite (proj2 (Z.mod_divide (bitSlice x 25 32 * 2^25) (2^15) ltac:(lia))) in J
    by (exists (bitSlice x 25 32 * 1024);lia).
 rewrite Z.lor_0_l in J.
 assert (B:0<=bitSlice x 0 15<2^15).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. apply Z.mod_pos_bound;lia. }
 rewrite (Z.mod_small _ _ B) in J. change (bitSlice x 0 15=115) in J.
 split;[exact J|]. rewrite J in E.
 apply (f_equal (fun z=>Z.shiftr z 25)) in E. cbn beta in E.
 rewrite Z.shiftr_lor,Z.shiftr_shiftl_l in E by lia.
 change (Z.lor (Z.shiftl (bitSlice x 25 32) 0) 0=9) in E.
 now rewrite Z.shiftl_0_r,Z.lor_0_r in E.
Qed.
Lemma part d st q o n : observed d st -> atwidth q 43 ->
 FenceFetch.sf_key (pick st 32 (t q 43 11))=0x12000073 ->
 0<=o -> 0<n -> o+n<=15 ->
 ev d st (tap_expr n (t q 43 (11+o)))=value n (cut 115 o n).
Proof.
 intros H Q K U V W. destruct (fields _ K) as [Low _].
 destruct (good_tap d st H n (t q 43 (11+o)) V
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [_ E].
 rewrite E,<-Low. f_equal.
 rewrite (nested _ 0 15 o n ltac:(lia) U V W).
 change (pick st n (t q 43 (11+o))=cut (bitSlice (word st (id q)) 11 (11+32)) o n).
 symmetry. exact (nested _ 11 32 o n ltac:(lia) U V ltac:(lia)).
Qed.
Lemma miss d st q l c:observed d st -> atwidth q 43 ->
 FenceFetch.sf_key (pick st 32 (t q 43 11))=0x12000073 ->
 drives l 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 c)) ->
 0<=c<2^32 -> FenceFetch.sf_key c<>0x12000073 ->
 PhysicalGuard.read d st (id l) false.
Proof.
 intros H Q K D U N.
 destruct (good_tap d st H 32 (t q 43 11) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V E].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
 change (value 1 (Z.land ((Z.b2z ((pick st 32 (t q 43 11) mod 2^32) =? (c mod 2^32)) mod 2) mod 2) 1)
   = value 1 0). rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ U).
 rewrite (proj2 (Z.eqb_neq (pick st 32 (t q 43 11)) c) ltac:(intro A;rewrite A in K;contradiction)). reflexivity.
Qed.
Lemma controls d st i:observed d st -> (i<8)%nat ->
 let p:=pins i in let x:=StqFastTypePins.port i in let q:=queue x in
 FenceFetch.sf_key (pick st 32 (t q 43 11))=0x12000073 ->
 code st q=115 /\ (forall k,In k (suppressed p) -> PhysicalGuard.read d st k false) /\
 PhysicalGuard.read d st (id (sf p)) true.
Proof.
 intros H I p x q K.
 pose proof (proj1 (StqFastTypePins.each _ I)) as Q. fold x q in Q.
 destruct (verified _ I) as (Dcmp&Dff&Dinv&Dsys&Dcc&Dside&Dcsr&Dseven&Dthree&Dmid&Drd&Dqual&Dsf&Dce&De&Dcb&Db&Dcm&Dm&Dcw&Dw&Dcs&Dsret&_). fold p x q in Dcmp,Dff,Dinv,Dsys,Dcc,Dside,Dcsr,Dseven,Dthree,Dmid,Drd,Dqual,Dsf,Dce,De,Dcb,Db,Dcm,Dm,Dcw,Dw,Dcs,Dsret.
 split.
 { destruct (fields _ K) as [B _]. apply (f_equal (fun z=>cut z 0 7)) in B. cbn beta in B.
   rewrite (nested _ 0 15 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in B.
   change (cut (bitSlice (word st (id q)) 11 (11+32)) 0 7=115) in B.
   rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in B. exact B. }
 pose proof (part d st q 0 7 H Q K ltac:(lia) ltac:(lia) ltac:(lia)) as P0.
 pose proof (part d st q 12 1 H Q K ltac:(lia) ltac:(lia) ltac:(lia)) as P1.
 pose proof (part d st q 13 1 H Q K ltac:(lia) ltac:(lia) ltac:(lia)) as P2.
 pose proof (part d st q 12 3 H Q K ltac:(lia) ltac:(lia) ltac:(lia)) as P3.
 pose proof (part d st q 7 5 H Q K ltac:(lia) ltac:(lia) ltac:(lia)) as P4.
 cbn [Z.add Pos.add PosDef.Pos.add_carry PosDef.Pos.succ] in P0,P1,P2,P3,P4.
 assert (Ha:PhysicalGuard.read d st (id (cmp p)) true).
 { apply (compute _ _ H _ _ _ _ _ _ Dcmp). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in P0. rewrite P0. reflexivity. }
 assert (Hb:PhysicalGuard.read d st (id (ff p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ Dff). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in P1,P2. rewrite P1,P2. reflexivity. }
 assert (Hc:PhysicalGuard.read d st (id (inv p)) true).
 { apply (compute _ _ H _ _ _ _ _ _ Dinv). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in Hb. rewrite Hb. reflexivity. }
 pose proof (TrapLogic.band d st H _ _ _ _ _ true true Dsys Ha Hc) as S.
 split.
 - pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dcc Ha Hb) as R.
   pose proof (TrapLogic.band d st H _ _ _ _ _ false _ Dcsr R (tap_bit _ _ H _ _ _ Dside)) as C.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true false De S
    (miss _ _ _ _ _ H Q K Dce ltac:(lia) ltac:(vm_compute;discriminate))) as M0.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true false Db S
    (miss _ _ _ _ _ H Q K Dcb ltac:(lia) ltac:(vm_compute;discriminate))) as M1.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dm S
    (miss _ _ _ _ _ H Q K Dcm ltac:(lia) ltac:(vm_compute;discriminate))) as M2.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dw S
    (miss _ _ _ _ _ H Q K Dcw ltac:(lia) ltac:(vm_compute;discriminate))) as M3.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dsret S
    (miss _ _ _ _ _ H Q K Dcs ltac:(lia) ltac:(vm_compute;discriminate))) as M4.
   intros k [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];assumption.
 - assert (F:PhysicalGuard.read d st (id (seven p)) true).
   { pose proof (proj2 (fields _ K)) as B.
     change (cut (bitSlice (word st (id q)) 11 (11+32)) 25 7=9) in B.
     rewrite (nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in B.
     change (pick st 7 (t q 43 36)=9) in B.
     destruct (good_tap d st H 7 (t q 43 36) ltac:(lia)
        ltac:(split;[exact Q|cbn [t offset size];lia])) as [_ E]. rewrite B in E.
     apply (compute _ _ H _ _ _ _ _ _ Dseven). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
     unfold ev in E. rewrite E. reflexivity. }
   assert (G:PhysicalGuard.read d st (id (three p)) true).
   { apply (compute _ _ H _ _ _ _ _ _ Dthree). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in P3. rewrite P3. reflexivity. }
   assert (J:PhysicalGuard.read d st (id (rd p)) true).
   { apply (compute _ _ H _ _ _ _ _ _ Drd). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in P4. rewrite P4. reflexivity. }
   pose proof (TrapLogic.band d st H _ _ _ _ _ true true Dmid F G) as M.
   pose proof (TrapLogic.band d st H _ _ _ _ _ true true Dqual M J) as U.
   exact (TrapLogic.band d st H _ _ _ _ _ true true Dsf S U).
Qed.
End PipelineSfenceGates.
