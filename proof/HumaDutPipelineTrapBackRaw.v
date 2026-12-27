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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeVec.
From Huma Require Import HumaDutPipelineTrapVector HumaDutStqFastTypeEval HumaDutStqFastTypePins
 HumaDutGprPermitTree HumaDutGprPermitPins HumaDutReclaim.
From Huma Require Import HumaDutPipelineTrapBackVector HumaDutPipelineSfencePins HumaDutPipelineSystemGates.
Module PipelineTrapBackRaw.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval PipelineSfencePins.
Definition instruction (brk:bool) := if brk then 1048691 else 115.
Definition kind (brk:bool) := if brk then 10 else 9.
Lemma off d st i br:observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 pick st 32 (t q 43 11)<>instruction br ->
 PhysicalGuard.read d st (PipelineTrapBackVector.control_id br i) false.
Proof.
 intros H I x q M. pose proof (proj1 (StqFastTypePins.each _ I)) as Q. fold x q in Q.
 destruct (verified _ I) as (_&_&_&Dsys&_&_&_&_&_&_&_&_&_&Dce&De&Dcb&Db&_).
 set (p:=pins i) in *. fold x q in Dce,Dcb.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Dsys)) as U.
 unfold PipelineTrapBackVector.control_id. fold p.
 destruct br.
 - pose proof (TrapLogic.band d st H _ _ _ _ _ _ _ Db U
    (PipelineSystemGates.compare _ _ _ _ _ H Q Dcb ltac:(lia))) as B.
   change (pick st 32 (t q 43 11)<>1048691) in M. rewrite (proj2 (Z.eqb_neq _ _) M),andb_false_r in B. exact B.
 - pose proof (TrapLogic.band d st H _ _ _ _ _ _ _ De U
    (PipelineSystemGates.compare _ _ _ _ _ H Q Dce ltac:(lia))) as B.
   change (pick st 32 (t q 43 11)<>115) in M. rewrite (proj2 (Z.eqb_neq _ _) M),andb_false_r in B. exact B.
Qed.
Lemma typed d st i br : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in
 StqWrite.cut (word st (id (raw x))) 0 5=kind br ->
 pick st 32 (t (queue x) 43 11)=instruction br.
Proof.
 intros H I x Kind. destruct (Z.eq_dec (pick st 32 (t (queue x) 43 11)) (instruction br)) as [Y|N];[assumption|].
 pose proof (off d st i br H I N) as Off.
 destruct (StqFastTypePins.each _ I) as (Q&T&A&D&_). fold x in Q,T,A,D.
 set (q:=queue x) in *.
 destruct (PipelineTrapBackVector.vector br _ _ _ H Off _ Q _ T) as (z&P&F).
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite StqWrite.cut_zero in Kind by lia.
 rewrite (MatchFtqBus.same _ _ _ _ _ M),(Z.mod_small _ _ (proj1 M)) in Kind.
 destruct (accepts st q) in Kind;[|destruct br;discriminate].
 destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
   ltac:(split;[exact Q|cbn [t offset size];lia])) as [Bounds _].
 exfalso. exact (PipelineTrapBackVector.exclude br _ _ (F (PipelineTrapBackVector.wires br _ _ I Bounds)) Kind).
Qed.
End PipelineTrapBackRaw.
