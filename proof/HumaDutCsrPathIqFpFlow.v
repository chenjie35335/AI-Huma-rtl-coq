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
From Huma Require Import HumaDutGprOpFlow HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutCsrPathIqFpMask HumaDutCsrPathIqByVersion HumaDutStqFastTypeQBDMux HumaDutCsrPathIqRawPins HumaDutGprPermit.
Module CsrPathIqFpFlow.
Import MatchTree MatchExtract MatchPipe MatchDecodeBus CsrPathIqFpMask.
Inductive part := A | B.
Definition length (_:part):=1.
Definition dpos e:=match e with A=>11|B=>10 end.
Definition idx e:=match e with A=>5|B=>4 end.
Definition pins e:=match e with
|A=>[L 135186 506 167;L 137687 506 191;L 140172 506 215;L 142703 506 239;L 145242 506 263;L 147789 507 15;L 150287 507 39;L 152772 507 63]
|B=>[L 135194 506 168;L 137690 506 192;L 140180 506 216;L 142707 506 240;L 145251 506 264;L 147791 507 16;L 150291 507 40;L 152776 507 64] end.
Definition pin e i:=nth i (pins e) (L 0 0 0).
Definition raw e i:=id (pin e i).
Definition dec e i:=match e with A=>id (CsrPathIqRawPins.w i 1)|B=>id (StqFastTypeQBDMux.floating i) end.
Definition off e i := high i-146+dpos e.
Definition feeds e i :=
 let a:=decode_stage i in let w:=length e in
 seek bus (off e i) w=Some (output_key i,dpos e) /\
 seek (fresh a) (dpos e) w=Some (raw e i,0) /\ seek (stale a) (dpos e) w=Some (dec e i,0) /\
 d_ff i w (dec e i) (off e i).
Lemma layout e i : (i<8)%nat -> feeds e i.
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition db e st i := slice st (single (dec e i)) (length e).
Lemma latchD start env s j i e :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let st:=fst (s j) in db e (fst (s (S j))) i =
    if powered (env j) then if take_decode st then slice st (single (raw e i)) (length e) else db e st i else 0.
Proof.
  intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [v [G U]].
  destruct (layout e i I) as (A & B & C & F).
  unfold db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ G U F ltac:(lia)).
  destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
  pose proof (evaluate d _ bus H checked_bus) as V. rewrite width_bus in V.
  rewrite (mask _ _ _ _ _ _ _ _ _ H R bus_eq ltac:(lia) V).
  destruct (powered _).
  - assert (M:0<=off e i /\ off e i+length e<=width_of_tree bus) by
      (rewrite width_bus;unfold off,high;destruct e;unfold length,dpos;lia).
    rewrite (extract (fst (s j)) bus (off e i) (length e) (output_key i) (dpos e) checked_bus (proj1 M)
      ltac:(destruct e;unfold length;lia) (proj2 M) A).
    exact (GprOpFlow.stage_value d st (decode_stage i) 178 146 122 177216 (dpos e) (raw e i) (dec e i) (length e) H
      (proj1 (Forall_forall _ _) MatchDecode.certified_all _ (@nth_In stage i MatchDecode.stages MatchDecode.s0 I))
      (tap_bit d st H 177216 538 121 ltac:(vm_compute;auto))
      ltac:(destruct e;unfold dpos;lia) ltac:(destruct e;unfold length;lia) ltac:(destruct e;unfold length,dpos;lia) B C).
  - unfold cut,StqWrite.cut,bitSlice. now rewrite Z.shiftr_0_l,Z.land_0_l.
Qed.
Lemma circuit i e : (i<8)%nat ->
 drives (pin e i) 1 (VExprBinOp VBinBAnd (tap_expr 1 (t (root (enhanced i)) 7 (idx e))) (op (GprPermitTree.valid (GprPermitPins.port i)))).
Proof. intro I. destruct e;do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma zero d st i e:observed d st -> (i<8)%nat -> word st (raw e i)=0.
Proof.
 intros H I. assert (R:4<=idx e<=5) by (destruct e;cbv [idx];lia).
 destruct (CsrPathIqFpMask.vector d st H (idx e) ltac:(lia) _ _ (wired _ I) (allowed _ _ I R)) as (z & G & Z).
 rewrite <- (MatchFtqBus.same _ _ _ _ _ G) in Z.
 pose proof (GprPositiveBit.tap d st H _ 7 (idx e) false (GprPositiveFields.fp_w _ (wired _ I)) ltac:(lia) ltac:(lia) Z) as ZERO.
 destruct (GprPermitPins.each _ I) as (_&V&_).
 pose proof (tap_bit _ _ H _ _ _ V) as T.
 assert (Q:PhysicalGuard.read d st (raw e i) false).
 { apply (compute _ _ H _ _ _ _ _ _ (circuit _ e I)).
   unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in T.
   rewrite ZERO,T. destruct (flag _ _);reflexivity. }
 unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Q)). reflexivity.
Qed.
Theorem decoded init env s p i e : DutTrace.legal init env s (S p) -> (i<8)%nat ->
 flag (fst(s(S p))) (dec e i)=false.
Proof.
 intros L I.
 assert (Z:db e (fst(s(S p))) i=0).
 { induction p as [|p IH];rewrite (latchD _ _ _ _ _ _ L I).
   - now rewrite (GprPermit.reset0 _ _ _ _ L).
   - pose proof (DutEdge.previous _ _ _ _ L) as U. destruct (powered _);[|reflexivity].
     destruct (take_decode _);[|apply IH;exact U].
     destruct (Frame.at_edge _ _ _ _ U) as [d H]. change (cut (word (fst(s(S p))) (raw e i)) 0 1=0).
     now rewrite (zero _ _ _ _ H I). }
 unfold flag. change (cut (word (fst(s(S p))) (dec e i)) 0 1=0) in Z.
 unfold cut in Z. rewrite StqWrite.cut_zero in Z by lia.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (V:located 863 (Z.to_nat (dec e i-256082)) (dec e i) 1) by (destruct e;do 8 (destruct i;[vm_compute;auto|]);lia).
  rewrite Z.mod_small in Z by exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ V)). now rewrite Z.
Qed.
End CsrPathIqFpFlow.
