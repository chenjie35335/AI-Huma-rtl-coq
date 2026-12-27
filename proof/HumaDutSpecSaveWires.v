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
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutResultCheck.
Module SpecSaveWires.
Definition pages:=[539;586;587;588;589;590;591;592;593;594;595;596;597;598;599;600;601;602;603;604;605;606;607;608;609;610;611;612;613;614;615;616;617;618;619;620;621;624;640;641;642]%nat.
Local Lemma all_ext (f g:nat -> bool) ns :
  (forall i, f i=g i) -> forallb f ns=forallb g ns.
Proof. intro A. induction ns;cbn [forallb];[reflexivity|now rewrite A,IHns]. Qed.
Local Lemma same_check ps m q :
  test (WbRobMask.cache ps) q=test (ResultCheck.cache m) q.
Proof.
  unfold test,GprPermitFast.shape_b.
  rewrite WbRobMask.cache_ok,ResultCheck.cache_ok.
  f_equal;[f_equal|];try reflexivity;apply all_ext;intro i;
    unfold GprPermitFast.drives_b;now rewrite WbRobMask.cache_ok,ResultCheck.cache_ok.
Qed.
Local Definition mask := Eval vm_compute in
  map (fun n=>existsb (Nat.eqb n) pages) (seq 0 (S (fold_right Nat.max O pages))).
Lemma tested:(let f:=WbRobMask.cache pages in forallb (test f) (seq 0 32))=true.
Proof.
  change (forallb (test (WbRobMask.cache pages)) (seq 0 32) = true).
  rewrite (all_ext _ _ _ (same_check pages mask)). vm_compute. reflexivity.
Qed.
Lemma generic ps q:test (WbRobMask.cache ps) q=true ->
 id (acc q 7)=id (SpecRegister.payload (SpecRegister.row q)) /\ atwidth (ctl q) 8 /\
 (forall i,(i<8)%nat -> drives (leaf q i) 238 (arg q i)) /\
 (forall i,(i<7)%nat -> drives (acc q (S i)) 238 (merge q i)).
Proof.
 intro A.
 unfold test in A. rewrite !andb_true_iff,Z.eqb_eq in A.
 destruct A as (((R&B)&C)&D). split;[exact R|]. split.
 - apply GprPermitFast.shape_ok in B. unfold WbRobMask.shape in B. now rewrite WbRobMask.cache_ok in B.
 - split;intros i I;[rename C into E|rename D into E];
   apply forallb_forall with (x:=i) in E;try (apply in_seq;lia);
   apply GprPermitFast.drives_ok in E;unfold WbRobMask.eqn_at in E;
   now rewrite WbRobMask.cache_ok in E.
Qed.
Lemma checked q:(q<32)%nat ->
 id (acc q 7)=id (SpecRegister.payload (SpecRegister.row q)) /\ atwidth (ctl q) 8 /\
 (forall i,(i<8)%nat -> drives (leaf q i) 238 (arg q i)) /\
 (forall i,(i<7)%nat -> drives (acc q (S i)) 238 (merge q i)).
Proof.
 intro Q. apply (generic pages). pose proof tested as A. cbv zeta in A.
 apply forallb_forall with (x:=q) in A;[exact A|apply in_seq;lia].
Qed.
Lemma data i:(i<8)%nat -> well (bus i) /\ width_of_tree (bus i)=238 /\
 MatchExtract.seek (bus i) 0 7=Some (id (low i),0).
Proof.
 assert (C:forallb (fun j=>MatchExtract.ok (MatchExtract.pages [575;584;585]%nat) (bus j)) (seq 0 8)=true)
   by (vm_compute;reflexivity).
 intro I. split.
 - apply (MatchExtract.checked [575;584;585]%nat).
   apply forallb_forall with (x:=i) in C;[exact C|apply in_seq;lia].
 - do 8 (destruct i;[split;reflexivity|]);lia.
Qed.
End SpecSaveWires.
