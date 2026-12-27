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
From Huma Require Import HumaDutPipelineFetchHit HumaDutStqStaMode.
Module PipelineFetchHitTail.
Import PipelineFetchReport PipelineFetchHit.

Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).


Definition supported:=PtwRefResult.supported (root old i) (child old i)=true.
Definition direct u:=
 ((word old 235493=?0) || (word old 235493=?1)) &&
 (flag (fst(s u)) 160006 || (negb (flag (fst(s u)) 177152) && flag (fst(s u)) 159860)).
Definition routed (pass fail:Prop):=forall t u,FrontWalk.lookup env s j t u ->
 if direct u then pass else fail.
Lemma exists_lookup:exists t u,FrontWalk.lookup env s j t u.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 exact (FrontWalk.reached _ _ _ _ L (FrontRetired.initialized _ _ _ _ _ P
   (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)))).
Qed.
Lemma reduce (A B:Prop):
 (forall t u,FrontWalk.lookup env s j t u -> direct u=true -> (A <-> B)) ->
 (A <-> routed B A).
Proof.
 intros X. split.
 - intros R t u Q. destruct (direct u) eqn:D;[exact (proj1 (X t u Q D) R)|exact R].
 - intro R. destruct exists_lookup as (t&u&Q). specialize (R t u Q).
   destruct (direct u) eqn:D;[exact (proj2 (X t u Q D) R)|exact R].
Qed.
Lemma selected t u:PtwLineRecords.enabled old=true -> FrontWalk.lookup env s j t u -> direct u=true ->
 accepts old i=negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i) /\
 (FetchValid.fault old i=false -> PipelineFetchPage.matches env s j).
Proof.
 intros On Q D. unfold direct in D. rewrite !andb_true_iff,!orb_true_iff,andb_true_iff,negb_true_iff,!Z.eqb_eq in D.
 destruct D as [M F].
 assert (X:exists m,word old 235493=HumaPtwAccess.mode_code m).
 { destruct M as [M|M];[exists HumaPtwAccess.User|exists HumaPtwAccess.Supervisor];exact M. }
 destruct X as [m A].
 destruct (correct _ _ _ _ L E N0 On t u m Q F A) as [V P].
 fold old i in V. split;[|exact P]. unfold accepts. rewrite On,A,!PtwRefFault.shape,PtwRefResult.fold_result,V. reflexivity.
Qed.
Definition fetch:=PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\ routed supported (accepts old i=true /\ PipelineFetchPage.matches env s j).
Definition tail:=if LdEnable.trap old then True else fetch /\ PipelineDataPacket.data env s j.
Theorem regular:PipelinePacketTail.tail env s j <-> tail.
Proof.
 unfold PipelinePacketTail.tail,tail,PipelinePacketTail.fetch,fetch. fold old i.
 destruct (LdEnable.trap old) eqn:T;[reflexivity|]. apply and_iff_compat_r.
 pose proof (PipelineFetchClean.fault _ _ _ _ L E N0 T) as Z. fold old i in Z.
 assert (Q:forall On:PtwLineRecords.enabled old=true, accepts old i=true /\ PipelineFetchPage.matches env s j <->
    routed supported (accepts old i=true /\ PipelineFetchPage.matches env s j)).
 { intro On. apply reduce. intros t u R D. destruct (selected _ _ On R D) as [W P].
   rewrite W,Z. cbn [negb andb]. unfold supported. split;[exact (@proj1 _ _)|intro X;exact (conj X (P Z))]. }
 split.
 - intros K On. destruct (K On) as (X&Y&W). exact (conj Y (proj1 (Q On) (conj X W))).
 - intros K On. destruct (K On) as (Y&W). destruct (proj2 (Q On) W) as [A B]. exact (conj A (conj Y B)).
Qed.
Let tag:=word old 89888.
Definition sync:=(PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\
 (tag=64 -> ~PtwRecords.fetch_link (WalkNext.fetch old i) 0) /\
 routed (negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i)=negb (tag=?64))
  (accepts old i=negb (tag=?64) /\ (tag<>64 -> PipelineFetchPage.matches env s j))) /\
 (StqStaMode.direct old=false -> PipelineDataPacket.fault env s j).
Theorem synchronous:PipelinePacketTail.sync env s j <-> sync.
Proof.
 unfold PipelinePacketTail.sync,sync. fold old i tag. apply and_iff_compat_r.
 assert (Q:forall On:PtwLineRecords.enabled old=true,
   (accepts old i=negb (tag=?64) /\ (tag<>64 -> PipelineFetchPage.matches env s j)) <->
   routed (negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i)=negb (tag=?64))
   (accepts old i=negb (tag=?64) /\ (tag<>64 -> PipelineFetchPage.matches env s j))).
 { intro On. apply reduce. intros t u R D. destruct (selected _ _ On R D) as [W P].
   rewrite W. split;[exact (@proj1 _ _)|]. intro X. split;[exact X|].
   intro A. rewrite (proj2 (Z.eqb_neq _ _) A) in X.
   apply P. destruct (FetchValid.fault old i);[discriminate|reflexivity]. }
 split.
 - intros K On. destruct (K On) as (X&Y&Z&W). exact (conj Y (conj Z (proj1 (Q On) (conj X W)))).
 - intros K On. destruct (K On) as (Y&Z&W). destruct (proj2 (Q On) W) as [A B]. exact (conj A (conj Y (conj Z B))).
Qed.
End Run.
End PipelineFetchHitTail.
