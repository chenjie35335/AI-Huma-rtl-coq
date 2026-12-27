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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprOpPins HumaDutGprLastImmPins HumaDutStqFastTypeFlow.
Module GprOpFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus.
Inductive part := Kind | SrcPC | SrcImm | WordOp | Fn3 | Fn7.
Definition length e:= match e with Kind=>5 |Fn3=>3|Fn7=>7|_=>1 end.
Definition dpos e:= match e with Kind=>113|SrcPC=>108|SrcImm=>107|WordOp=>106|Fn3=>103|Fn7=>96 end.
Definition rpos e:= match e with Kind=>109|SrcPC=>102|SrcImm=>101|WordOp=>100|Fn3=>97|Fn7=>90 end.
Definition raw e i:=let p:=GprOpPins.pin i in match e with
 | Kind=>StqFastTypeFlow.raw i |SrcPC=>id (GprOpPins.pc p)
 | SrcImm=>id (GprLastImmPins.out (GprLastImmPins.pin i))
 | WordOp=>id (GprOpPins.iw p) |Fn3=>id (GprOpPins.f3 p)|Fn7=>id (GprOpPins.f7 p) end.
Definition dec e i:=dkey i + match e with Kind=>9|SrcPC=>16|SrcImm=>20|WordOp=>11|Fn3=>5|Fn7=>6 end.
Definition ren e i:=rkey i + match e with Kind=>12|SrcPC=>20|SrcImm=>24|WordOp=>11|Fn3=>5|Fn7=>6 end.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let b:=rename_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 seek (fresh b) (rpos e) w=Some (dec e i,0) /\ seek (stale b) (rpos e) w=Some (ren e i,0) /\
 d_ff i w (dec e i) (off e i) /\ MatchPipeEdge.r_ff w (ren e i) i (rpos e).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma stage_value d st a w x y ctl o k l n :
  observed d st -> correct w x y ctl a -> PhysicalGuard.read d st ctl (flag st ctl) ->
  0<=o -> 0<n -> o+n<=w ->
  seek (fresh a) o n=Some (k,0) -> seek (stale a) o n=Some (l,0) ->
  cut (word st (id (dest a))) o n =
    if flag st ctl then slice st (single k) n else slice st (single l) n.
Proof.
  intros H [[D [W [B _]]] [T U]] R O N X A C.
  pose proof (evaluate d st _ H T) as M. rewrite W in M.
  pose proof (evaluate d st _ H U) as Y. rewrite B in Y.
  rewrite (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) R M Y)).
  destruct (flag st ctl).
  - exact (extract st (fresh a) o n k 0 T O N ltac:(lia) A).
  - exact (extract st (stale a) o n l 0 U O N ltac:(lia) C).
Qed.
Definition db e st i := slice st (single (dec e i)) (length e).
Definition rb e st i := slice st (single (ren e i)) (length e).
Definition wb e st i := cut (word st (in_key i)) (rpos e) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e i I) as (A & B & C & _ & _ & F & _).
  unfold db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=off e i /\ off e i+length e<=width_of_tree bus) by
      (rewrite width_bus;unfold off,high;destruct e;cbn [length dpos];lia).
    rewrite (extract (fst (s j)) bus (off e i) (length e) (output_key i) (dpos e) checked_bus (proj1 M)
      ltac:(destruct e;cbn [length];lia) (proj2 M) A).
    exact (stage_value d st (decode_stage i) 178 146 122 177216 (dpos e) (raw e i) (dec e i) (length e) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto))
      ltac:(destruct e;cbn [dpos];lia) ltac:(destruct e;cbn [length];lia) ltac:(destruct e;cbn [length dpos];lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.
Lemma latchR start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  rb e (fst (s (S j))) i = wb e (fst (s j)) i.
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e _ I) as (_&_&_&_&_&_&T).
  exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U T ltac:(lia)).
Qed.
Lemma dispatch start env s j i e :
  DutTrace.legal start env s j -> (i<8)%nat ->
  let st:=fst (s j) in wb e st i =
  if powered (env j) then if take_rename st then db e st i else rb e st i else 0.
Proof.
  intros L I st. destruct (reset _ _ _ _ L) as [d [H R]].
  destruct (certified i I) as (_&_&_&_&_&_&_&_&T&X).
  destruct (layout e i I) as (_&_&_&A&B&_).
  unfold wb,st. rewrite (mask _ _ _ _ _ _ _ _ _ H R T ltac:(lia) (PhysicalPc.get d st H _ _ _ _ X)).
  destruct (powered _);[|destruct e;reflexivity].
  exact (stage_value d st (rename_stage i) 212 180 118 223849 (rpos e) (dec e i) (ren e i) (length e) H
    (proj1 (Forall_forall _ _) MatchRename.certified_all _ (@nth_In stage i MatchRename.stages MatchRename.s0 I))
    (tap_bit d st H 223849 453 15 ltac:(vm_compute;auto))
    ltac:(destruct e;cbn [rpos];lia) ltac:(destruct e;cbn [length];lia) ltac:(destruct e;cbn [length rpos];lia) A B).
Qed.
End GprOpFlow.
