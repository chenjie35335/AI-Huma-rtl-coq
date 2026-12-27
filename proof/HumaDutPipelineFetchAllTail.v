From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutWalkNextPa HumaDutPtwNextQuery HumaDutPtwNextPair HumaDutStqWrite.
Import PtwQuery.
From Huma Require Import HumaDutPtwNextRecords HumaDutPtwNextBypass HumaDutPtwNextDirect
  HumaDutWalkNextIqOrigin HumaDutWalkNextIqPte HumaDutWalkNextIqLookup HumaDutWalkNextIqSaved
  HumaDutMatchFtqOrigin HumaDutMatchFtqRead HumaDutMatchFront.
From Huma Require Import HumaDutPtwNextRetire.
From Huma Require Import HumaDutPtwNextPage HumaDutWalkNextBareFtq
  HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutPtwNextItlb HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchDiagField.
From Huma Require Import HumaDutPtwNextLookup HumaDutPtwNextLookupValid HumaDutPtwNextDelivered
  HumaDutWalkNextBare HumaDutWalkNextBareIdle.
From Huma Require Import HumaDutPtwNextLookupRecords HumaDutPtwNextLineRecords
 HumaDutFrontRetired HumaDutFrontWalk HumaDutWalkNextIqRoute HumaDutStqFastTypeQNoA
 HumaDutPipelineWalk HumaDutPipelineFetchExact HumaDutFrontContext.
From Huma Require Import HumaDutPipelineItlbGate HumaDutPipelineItlbHit HumaDutPipelineItlbValid
 HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextRecent HumaDutPtwNextLineHistory HumaDutPtwNextRefFault
 HumaDutPipelineFetchClean HumaDutPipelineTrapStepRecords HumaDutPipelineMajorRetired HumaDutPipelineFetchReport
 HumaDutPipelineClosure HumaDutLdEnable HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineFetchValidBits HumaDutPtwNextRefResult HumaDutPtwNextRefRecords
 HumaDutPtwNextIwalk HumaDutPtwNextLookupAccess HumaDutPtwNextAccess HumaDutStq HumaDutPtwNextWays HumaDutPtwNextHot
 HumaDutArbBus HumaDutReclaim HumaDutNpcDeepBackLeast HumaDutPtwNextSelect.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextPhysical.
From Huma Require Import HumaDutPipelineFetchPage HumaDutPipelinePacketTail HumaDutPipelineDataPacket.
From Huma Require Import HumaDutPipelineFetchHit HumaDutPipelineFetchHitTail HumaDutPipelineFetchMiss HumaDutPipelineFetchSlowPath
 HumaDutPipelineFetchSlowFault HumaDutPipelineFetchSlowAddress HumaDutPipelineFetchSlowBits HumaDutPtwNextFetch HumaDutPtwNextResult HumaDutPtwNextPayload HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPipelineFetchSlowResult HumaDutStqStaMode.
From Huma Require Import HumaDutPipelineFetchOtherPerm HumaDutPipelineFetchOtherResult HumaDutPipelineFetchSlowTail.
From Coq Require Import btauto.Btauto.
Module PipelineFetchAllTail.
Import PipelineFetchReport.
Lemma free x l p: (p=?0)=false -> (p=?1)=false ->
 PtwRefFault.check x l p=
 (PtwRefFault.leaf x l HumaPtwAccess.User || PtwRefFault.leaf x l HumaPtwAccess.Supervisor).
Proof.
 intros P Q. rewrite <-!PtwRefFault.shape. unfold PtwRefFault.check,PtwRefFault.exec.
 rewrite P,Q. cbn [HumaPtwAccess.mode_code Z.eqb Pos.eqb]. btauto.
Qed.
Lemma combined x y p: (p=?0)=false -> (p=?1)=false ->
 PtwRefFault.table x && PtwRefFault.check y false p || PtwRefFault.check x true p=
 PipelineFetchOtherResult.valid x y && PtwRefResult.supported x y.
Proof.
 intros P Q. rewrite !free by assumption. unfold PipelineFetchOtherResult.valid.
 rewrite andb_orb_distrib_l,<-!PtwRefResult.fold_result. btauto.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).


Definition supported:=PtwRefResult.supported (root old i) (child old i)=true.
Lemma selected:PtwLineRecords.enabled old=true ->
 accepts old i=negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i) /\
 (FetchValid.fault old i=false -> PipelineFetchPage.matches env s j).
Proof.
 intro On. destruct (PipelineFetchSlowTail.recognized s j) eqn:M.
 - exact (PipelineFetchSlowTail.selected _ _ _ _ L E N0 On M).
 - unfold PipelineFetchSlowTail.recognized in M. apply orb_false_iff in M.
   destruct (PipelineFetchOtherResult.correct _ _ _ _ L E N0 On M) as [V P].
   fold old i in V. split;[|exact P]. unfold accepts. rewrite On,(combined _ _ _ (proj1 M) (proj2 M)),V. reflexivity.
Qed.
Definition fetch:=PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\ supported.
Definition tail:=if LdEnable.trap old then True else fetch /\ PipelineDataPacket.data env s j.
Theorem regular:PipelinePacketTail.tail env s j <-> tail.
Proof.
 unfold PipelinePacketTail.tail,tail,PipelinePacketTail.fetch,fetch. fold old i.
 destruct (LdEnable.trap old) eqn:T;[reflexivity|]. apply and_iff_compat_r.
 pose proof (PipelineFetchClean.fault _ _ _ _ L E N0 T) as Z. fold old i in Z.
 assert (Q:forall On:PtwLineRecords.enabled old=true, accepts old i=true /\ PipelineFetchPage.matches env s j <->
    supported).
 { intro On. destruct (selected On) as [W P].
   rewrite W,Z. cbn [negb andb]. unfold supported. split;[exact (@proj1 _ _)|intro X;exact (conj X (P Z))]. }
 split.
 - intros K On. destruct (K On) as (X&Y&W). exact (conj Y (proj1 (Q On) (conj X W))).
 - intros K On. destruct (K On) as (Y&W). destruct (proj2 (Q On) W) as [A B]. exact (conj A (conj Y B)).
Qed.
Let tag:=word old 89888.
Definition sync:=(PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\
 (tag=64 -> ~PtwRecords.fetch_link (WalkNext.fetch old i) 0) /\
 (negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i)=negb (tag=?64))) /\
 (StqStaMode.direct old=false -> PipelineDataPacket.fault env s j).
Theorem synchronous:PipelinePacketTail.sync env s j <-> sync.
Proof.
 unfold PipelinePacketTail.sync,sync. fold old i tag. apply and_iff_compat_r.
 assert (Q:forall On:PtwLineRecords.enabled old=true,
   (accepts old i=negb (tag=?64) /\ (tag<>64 -> PipelineFetchPage.matches env s j)) <->
   (negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i)=negb (tag=?64))).
 { intro On. destruct (selected On) as [W P].
   rewrite W. split;[exact (@proj1 _ _)|]. intro X. split;[exact X|].
   intro A. rewrite (proj2 (Z.eqb_neq _ _) A) in X.
   apply P. destruct (FetchValid.fault old i);[discriminate|reflexivity]. }
 split.
 - intros K On. destruct (K On) as (X&Y&Z&W). exact (conj Y (conj Z (proj1 (Q On) (conj X W)))).
 - intros K On. destruct (K On) as (Y&Z&W). destruct (proj2 (Q On) W) as [A B]. exact (conj A (conj Y (conj Z B))).
Qed.
End Run.

End PipelineFetchAllTail.
