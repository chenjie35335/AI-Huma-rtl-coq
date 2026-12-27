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
From Huma Require Import HumaDutGprLastImmRaw HumaDutGprLastImmPins HumaDutGprLastElim HumaDutGprLastElimGate.
Module GprLastElimFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Definition raw i:=id (GprLastImmPins.out (GprLastImmPins.pin i)).
Definition dec := GprLastElim.immpin.
Definition ren i := rkey i+14.
Definition fresh_bit i := id (GprLastElim.top (GprLastElim.lane i)).
Definition off i := high i-39.
Definition feeds i :=
 let a:=decode_stage i in let b:=rename_stage i in
 seek bus (off i) 1=Some (output_key i,107) /\
 seek (fresh a) 107 1=Some (raw i,0) /\ seek (stale a) 107 1=Some (dec i,0) /\
 seek (fresh b) 132 1=Some (fresh_bit i,0) /\ seek (stale b) 132 1=Some (ren i,0) /\
 d_ff i 1 (dec i) (off i) /\ MatchPipeEdge.r_ff 1 (ren i) i 132.
Lemma layout i : (i<8)%nat -> feeds i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma stage_value d st a w x y ctl o k l :
  observed d st -> correct w x y ctl a -> PhysicalGuard.read d st ctl (flag st ctl) ->
  0<=o -> o+1<=w ->
  seek (fresh a) o 1=Some (k,0) -> seek (stale a) o 1=Some (l,0) ->
  cut (word st (id (dest a))) o 1 =
    if flag st ctl then slice st (single k) 1 else slice st (single l) 1.
Proof.
  intros H [[D [W [B _]]] [T U]] R O X A C.
  pose proof (evaluate d st _ H T) as M. rewrite W in M.
  pose proof (evaluate d st _ H U) as N. rewrite B in N.
  rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) R M N)).
  destruct (flag st ctl).
  - exact (extract st (fresh a) o 1 k 0 T O ltac:(lia) ltac:(lia) A).
  - exact (extract st (stale a) o 1 l 0 U O ltac:(lia) ltac:(lia) C).
Qed.
Definition db st i := slice st (single (dec i)) 1.
Definition rb st i := slice st (single (ren i)) 1.
Definition wb st i := cut (word st (in_key i)) 132 1.
Lemma latchD start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw i)) 1 else db st i else 0.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (layout i I) as (A & B & C & _ & _ & F & _).
  unfold db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=off i /\ off i+1<=width_of_tree bus) by (rewrite width_bus;unfold off,high;lia).
    rewrite (extract (fst (s j)) bus (off i) 1 (output_key i) 107 checked_bus (proj1 M) ltac:(lia) (proj2 M) A).
    exact (stage_value d st (decode_stage i) 178 146 122 177216 107 (raw i) (dec i) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto)) ltac:(lia) ltac:(lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.
Lemma latchR start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb (fst (s (S j))) i = wb (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (layout _ I) as (_&_&_&_&_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb st i =
  if powered (env j) then if take_rename st then slice st (single (fresh_bit i)) 1 else rb st i else 0.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&X).
  destruct (layout i I) as (_&_&_&A&B&_).
  unfold wb,st. rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ X)).
  destruct (powered _);[|reflexivity].
  exact (stage_value d st (rename_stage i) 212 180 118 223849 132 (fresh_bit i) (ren i) H
    (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I))
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto)) ltac:(lia) ltac:(lia) A B).
Qed.
End GprLastElimFlow.
