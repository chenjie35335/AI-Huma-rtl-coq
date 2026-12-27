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
Module PipelineSystemGates.
Import StqFastTypeTree StqFastTypeGate PipelineSfenceVector PipelineSfencePins MatchExtract.
Definition special x:=x=0x30200073 \/ x=0x10200073 \/ x=0x10500073.
Definition classify x:=if x=?0x30200073 then 14 else if x=?0x10200073 then 15 else 11.
Definition selected p x:=id (if x=?0x30200073 then m p else if x=?0x10200073 then sret p else w p).
Definition off p x:=map id ([csr p;e p;b p;sf p] ++
  if x=?0x30200073 then [sret p;w p] else if x=?0x10200073 then [m p;w p] else [m p;sret p]).
Lemma cert i x : (i<8)%nat -> special x ->
 let p:=pins i in let v:=bits (StqFastTypePins.port i) in
 check (off p x) (selected p x) v=true /\ expect (selected p x) v=2*classify x.
Proof. intros I [->|[->| ->]]; do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma fields x : special x -> bitSlice x 0 15=115 /\ (bitSlice x 25 32 =? 9)=false.
Proof. intros [->|[->| ->]];split;reflexivity. Qed.
Lemma part d st q o n : observed d st -> atwidth q 43 ->
 special (pick st 32 (t q 43 11)) ->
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
Lemma compare d st q l c:observed d st -> atwidth q 43 ->
 drives l 1 (VExprBinOp VBinEq (tap_expr 32 (t q 43 11)) (RV.lit 32 c)) ->
 0<=c<2^32 -> PhysicalGuard.read d st (id l) (pick st 32 (t q 43 11)=?c).
Proof.
 intros H Q D U.
 destruct (good_tap d st H 32 (t q 43 11) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V E].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
 change (value 1 (Z.land ((Z.b2z ((pick st 32 (t q 43 11) mod 2^32) =? (c mod 2^32)) mod 2) mod 2) 1)
   = value 1 (Z.b2z (pick st 32 (t q 43 11)=?c))). rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ U).
 destruct (_=?_);reflexivity.
Qed.
Lemma controls d st i:observed d st -> (i<8)%nat ->
 let p:=pins i in let x:=StqFastTypePins.port i in let q:=queue x in
 let y:=pick st 32 (t q 43 11) in special y ->
 code st q=115 /\ (forall k,In k (off p y) -> PhysicalGuard.read d st k false) /\
 PhysicalGuard.read d st (selected p y) true.
Proof.
 intros H I p x q y K.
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
 pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dcc Ha Hb) as R.
 pose proof (TrapLogic.band d st H _ _ _ _ _ false _ Dcsr R (tap_bit _ _ H _ _ _ Dside)) as C.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true _ De S
    (compare _ _ _ _ _ H Q Dce ltac:(lia))) as M0.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true _ Db S
    (compare _ _ _ _ _ H Q Dcb ltac:(lia))) as M1.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true _ Dm S
    (compare _ _ _ _ _ H Q Dcm ltac:(lia))) as M2.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true _ Dw S
    (compare _ _ _ _ _ H Q Dcw ltac:(lia))) as M3.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true _ Dsret S
    (compare _ _ _ _ _ H Q Dcs ltac:(lia))) as M4.
 fold y in M0,M1,M2,M3,M4.
 assert (F:PhysicalGuard.read d st (id (seven p)) false).
 { pose proof (proj2 (fields _ K)) as B.
   change ((cut (bitSlice (word st (id q)) 11 (11+32)) 25 7=?9)=false) in B.
   rewrite (nested _ 11 32 25 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in B.
   change ((pick st 7 (t q 43 36)=?9)=false) in B.
   destruct (good_tap d st H 7 (t q 43 36) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [V E].
   apply (compute _ _ H _ _ _ _ _ _ Dseven). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in E. rewrite E.
   change (value 1 (Z.land ((Z.b2z ((pick st 7 (t q 43 36) mod 2^7) =? 9) mod 2) mod 2) 1)=value 1 0).
   now rewrite (Z.mod_small _ _ V),B. }
 pose proof (TrapLogic.band d st H _ _ _ _ _ false _ Dmid F (tap_bit _ _ H _ _ _ (width_of _ _ _ Dthree))) as M.
 pose proof (TrapLogic.band d st H _ _ _ _ _ false _ Dqual M (tap_bit _ _ H _ _ _ (width_of _ _ _ Drd))) as U.
 pose proof (TrapLogic.band d st H _ _ _ _ _ true false Dsf S U) as SF.
 destruct K as [K|[K|K]];rewrite K in M0,M1,M2,M3,M4 |- *;
   cbv [off selected Z.eqb Pos.eqb andb app map] in M0,M1,M2,M3,M4 |- *.
 all: split;[intros k [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];assumption|assumption].
Qed.
End PipelineSystemGates.
