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
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutMoveVector HumaDutNpc.
From Huma Require Import HumaDutMoveRaw HumaDutMoveTree HumaDutMoveSample.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutMoveFlow HumaDutCsrPathIqByVector.
Module CsrPathIqByDecode.
Import StqFastTypeTree StqFastTypeGate StqFastTypeEval MoveRaw.
Lemma read d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in let q:=queue x in
 code st q=115 -> accepts st q=true ->
 word st (id (out (lane i)))=pick st 5 (t q 43 26).
Proof.
 intros H I x q Code Ok.
 destruct (StqFastTypePins.each i I) as (Q & T & A & _).
 fold x q in Q,T,A. destruct (checked i I) as (M & D & _). fold x q in M,D.
 destruct (CsrPathIqByVector.vector _ _ H _ Q _ T (CsrPathIqByVector.pins _ I)) as (z & P & F).
 specialize (F Code). unfold CsrPathIqByVector.allowed in F. apply negb_true_iff in F.
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 rewrite Ok in V.
 destruct (good_tap d st H 1 (t (root (bits x)) 22 9) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [J G].
 assert (Z:pick st 1 (t (root (bits x)) 22 9)=0).
 { change (bitSlice (word st (id (root (bits x)))) 9 (9+1)=0).
   rewrite E,bitSlice_alt by lia. unfold bitSlice'. rewrite Z.testbit_eqb in F by lia.
   rewrite Z.eqb_neq in F. change (z/2^9 mod 2=0).
   pose proof (Z.mod_pos_bound (z/2^9) 2 ltac:(lia)). lia. }
 rewrite Z in G.
 destruct (good_tap d st H 5 (t q 43 26) ltac:(lia)
  ltac:(split;[exact Q|cbn [t offset size];lia])) as [B Y].
 set (r:=pick st 5 (t q 43 26)) in *.
 assert (R:ev d st (op (mid (lane i)))=value 6 r).
 { apply (compute _ _ H _ _ _ _ _ _ M).
   apply Pack.resize_same;[lia|lia|].
   unfold ev,source_reg,join,RV.cast in *. cbn [evalExpr sfbits]. rewrite G,Y.
   assert (N:r=Z.of_nat (Z.to_nat r)) by lia. rewrite N.
   assert (J0:(Z.to_nat r<32)%nat) by lia. remember (Z.to_nat r) as n.
   do 32 (destruct n;[reflexivity|]). lia. }
 assert (L:good d st 6 (op (out (lane i))) r).
 { split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|lia|].
   unfold ev,band,dup,op,join,node,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. cbn [evalExpr] in R. rewrite R,V.
   change (value 6 (Z.land (r mod 2^6 mod 2^6) (Z.ones 6))=value 6 r).
   now rewrite Z.land_ones,!Z.mod_mod,Z.mod_small by lia. }
 exact (MatchFtqBus.same _ _ _ _ _ L).
Qed.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus MoveFlow.
Definition safe x v f:=x mod 128=115 -> f=0 -> v=bitSlice x 15 20.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 6) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I O B.
 pose proof (read _ _ i H I) as Y.
 unfold StqFastTypeGate.code,StqFastTypeEval.accepts,pick,t in Y.
 cbv beta zeta in Y. cbn [offset Bus.key] in Y.
 rewrite (proj2 (proj2 (MoveRaw.checked i I))) in Y.
 change (StqWrite.cut (word st (queue_key i)) 11 32 mod 128=115) in O.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in O.
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=115) in O.
 rewrite (nested _ 11 32 0 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in O.
 specialize (Y O (proj2 (Z.eqb_eq _ _) B)).
 change (cut (word st (raw i)) 0 6=cut (bitSlice (word st (queue_key i)) 11 (11+32)) 15 5).
 rewrite (nested _ 11 32 15 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 unfold raw. rewrite Y,StqWrite.cut_zero by lia.
 apply Z.mod_small. pose proof (bitSlice_bounds 26 31 (word st (queue_key i))) as P.
 change (0<=bitSlice (word st (queue_key i)) 26 31<64). change (0<=bitSlice (word st (queue_key i)) 26 31<32) in P. lia.
Qed.
Lemma zero:safe 0 0 0. Proof. discriminate. Qed.
Lemma decoded_ok start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 safe (fst (fst (decoded (fst (s (S j))) i))) (db (fst (s (S j))) i) (Fault.db (fst (s (S j))) i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.

   rewrite (latchD _ _ _ _ _ L I),(Fault.latchD _ _ _ _ _ L I);
   match goal with |- safe _ ?v ?f => match type of L with DutTrace.legal _ _ _ ?n => change (safe (fst (fst (decoded (MatchReplay.at_cycle s n) i))) v f) end end;
   rewrite (MatchPipeEdge.decode _ _ _ _ _ L I);unfold MatchReplay.at_cycle.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
End CsrPathIqByDecode.
