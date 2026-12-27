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
Module MoveFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Module Fault := StqFastTypeFault.
Definition raw i:=id (MoveRaw.out (MoveRaw.lane i)).
Definition dec i:=dkey i+13.
Definition off i:=high i-12.
Definition feeds i:=
 let a:=decode_stage i in
 seek bus (off i) 6=Some (output_key i,134) /\
 seek (fresh a) 134 6=Some (raw i,0) /\ seek (stale a) 134 6=Some (dec i,0) /\
 d_ff i 6 (dec i) (off i).
Lemma layout i:(i<8)%nat -> feeds i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma stage_value d st a w x y ctl o k l :
  observed d st -> correct w x y ctl a -> PhysicalGuard.read d st ctl (flag st ctl) ->
  0<=o -> o+6<=w ->
  seek (fresh a) o 6=Some (k,0) -> seek (stale a) o 6=Some (l,0) ->
  cut (word st (id (dest a))) o 6 =
    if flag st ctl then slice st (single k) 6 else slice st (single l) 6.
Proof.
  intros H [[D [W [B _]]] [T U]] R O X A C.
  pose proof (evaluate d st _ H T) as M. rewrite W in M.
  pose proof (evaluate d st _ H U) as N. rewrite B in N.
  rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) R M N)).
  destruct (flag st ctl).
  - exact (extract st (fresh a) o 6 k 0 T O ltac:(lia) ltac:(lia) A).
  - exact (extract st (stale a) o 6 l 0 U O ltac:(lia) ltac:(lia) C).
Qed.
Definition db st i := slice st (single (dec i)) 6.
Lemma latchD start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw i)) 6 else db st i else 0.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (layout i I) as (A & B & C & F).
  unfold db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=off i /\ off i+6<=width_of_tree bus) by (rewrite width_bus;unfold off,high;lia).
    rewrite (extract (fst (s j)) bus (off i) 6 (output_key i) 134 checked_bus (proj1 M) ltac:(lia) (proj2 M) A).
    exact (stage_value d st (decode_stage i) 178 146 122 177216 134 (raw i) (dec i) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) ltac:(lia) ltac:(lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.

Definition safe x v f:=x mod 128=19 -> f=0 -> v=bitSlice x 15 20.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (raw i)) 6) (slice st (Loc (queue_key i) 10) 1).
Proof.
 intros H I O B.
 pose proof (MoveRaw.read _ _ i H I) as Y.
 unfold StqFastTypeGate.code,StqFastTypeEval.accepts,pick,t in Y.
 cbv beta zeta in Y. cbn [offset Bus.key] in Y.
 rewrite (proj2 (proj2 (MoveRaw.checked i I))) in Y.
 change (StqWrite.cut (word st (queue_key i)) 11 32 mod 128=19) in O.
 rewrite <- (StqWrite.cut_zero _ 7 ltac:(lia)) in O.
 change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 0 7=19) in O.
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
End MoveFlow.
