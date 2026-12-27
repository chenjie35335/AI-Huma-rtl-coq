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
From Huma Require Import HumaDutPipelineFetchHitTail HumaDutPipelineFetchMiss.
Module PipelineFetchResponse.
Import PipelineFetchReport PipelineFetchHit PipelineFetchHitTail.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).



Lemma source t u:FrontWalk.lookup env s j t u -> PtwLineRecords.enabled old=true ->
 exists v,(0<v<=j)%nat /\ PtwRecords.fetch_link (WalkNext.fetch old i) (PtwAligned.packet (fst(s v)) true) /\
 PtwValid.ready (fst(s v)) PtwValid.inst_c=true.
Proof.
 intros Q On.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ Prev N)) as R.
 pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as Ctx.
 unfold FrontContext.context in Ctx. injection Ctx as Sat M.
 destruct Q as (Path&(h&k&p&C&_)&_&Ready&Latest&[[Ub Bt] J]&V&Link).
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Stq.on_trace _ _ _ _ Lu) as [d [H U]].
 assert (P:flag (fst(s u)) 177151=true).
 { apply (PipelineFetchValidBits.enabled _ _ H V). unfold PtwLineRecords.enabled. rewrite Sat,M. exact On. }
 destruct C as (Ft & Src & Origin & _).
 destruct (MatchFront.selected _ _ _ _ _ _ _ Prev Ft Src) as [[K M0] _].
 pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
 pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
 pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Origin) as Wt.
 destruct (PtwLookupValid.valid _ _ _ _ _ Lt Wt Latest) as [Done _].

 assert (S:exists v,PtwItlb.source s u v).
 { destruct (flag (fst(s u)) 177152) eqn:B.
   - exists u. left. split;[unfold PtwDirect.bypassed;rewrite P,B;reflexivity|reflexivity].
   - destruct (PipelineFetchMiss.route _ _ H U P Done) as [D|D];[congruence|].
     destruct (PipelineFetchHit.hit _ _ H D) as [q W].
     destruct (PipelineItlbValid.history _ _ _ _ q Lu Ub (PipelineItlbHit.selected d _ q H W)) as (v&Last&_).
     exists v. right. exists q. exact (conj P (conj B (conj W Last))). }
 destruct S as [v X].
 destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(lia) X) as (A&B&G).
 exists v. split;[lia|]. split;[rewrite <-G;exact Link|exact B].
Qed.
Theorem nonzero: PtwLineRecords.enabled old=true -> ~PtwRecords.fetch_link (WalkNext.fetch old i) 0.
Proof.
 intros On [Zero _]. destruct (exists_lookup _ _ _ _ L E N0) as (t&u&Q).
 destruct (source _ _ Q On) as ([|v]&Time&(Top&_)&G);[lia|].
 pose proof (proj1 (PtwAligned.aligned _ _ _ _ true (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) G)) as A.
 rewrite Top,A in Zero. discriminate.
Qed.
Let tag:=word old 89888.
Definition sync:=(PtwLineRecords.enabled old=true ->
 PipelineFetchValidBits.addresses env s j /\
 PipelineFetchHitTail.routed env s j (negb (FetchValid.fault old i) && PtwRefResult.supported (root old i) (child old i)=negb (tag=?64))
  (accepts old i=negb (tag=?64) /\ (tag<>64 -> PipelineFetchPage.matches env s j))) /\
 (StqStaMode.direct old=false -> PipelineDataPacket.fault env s j).
Theorem synchronous:PipelineFetchHitTail.sync env s j <-> sync.
Proof.
 unfold PipelineFetchHitTail.sync,sync. apply and_iff_compat_r. fold old i tag.
 split.
 - intros F On. destruct (F On) as (A&_&B). exact (conj A B).
 - intros F On. destruct (F On) as [A B]. exact (conj A (conj (fun _=>nonzero On) B)).
Qed.
End Run.
End PipelineFetchResponse.
