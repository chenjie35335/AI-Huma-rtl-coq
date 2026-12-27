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
Module PipelineFetchHit.
Lemma marked st xs n:0<=n -> In n (map PtwCache.idx xs) ->
 Z.testbit (word st 159859) n=true -> exists q,PtwCache.selected st xs=Some q.
Proof.
 induction xs as [|x xs IH];intros B I Z;[contradiction|].
 cbn [PtwCache.selected]. destruct (pick st 1 (PtwCache.mask x)=?1) eqn:X;[eauto|].
 destruct I as [E|I];[|exact (IH B I Z)].
 change ((bitSlice (word st 159859) (PtwCache.idx x) (PtwCache.idx x+1)=?1)=false) in X.
 rewrite E,Reclaim.extract in X by lia. congruence.
Qed.
Lemma hit d st:observed d st -> flag st 159860=true -> exists q,PtwRows.hit st=Some q.
Proof.
 intros H B. destruct (PtwHot.circuit _ _ H) as [X Y].
 rewrite Y,negb_true_iff,Z.eqb_neq in B.
 pose proof (proj1 (ArbBus.evaluate _ _ _ H (proj1 PtwHot.layout))) as V. rewrite (proj2 PtwHot.layout) in V.
 destruct (NpcDeepBackLeast.marked (ArbBus.val st PtwHot.hits) 64%nat ltac:(change (0<ArbBus.val st PtwHot.hits<2^64);lia)) as (k&K&M).
 unfold PtwRows.hit. apply (marked st _ (Z.of_nat k) ltac:(lia)).
 - assert (A:map PtwCache.idx PtwWays.ways=rev (map Z.of_nat (seq 0 64))) by reflexivity.
   rewrite A,<-in_rev. apply in_map. apply in_seq;lia.
 - rewrite X. exact M.
Qed.
Definition fast st:=flag st 160006=true \/ (flag st 177152=false /\ flag st 159860=true).
Lemma source init env s u:DutTrace.legal init env s u -> (0<u)%nat ->
 let st:=fst(s u) in flag st 177151=true -> fast st -> exists v,PtwIwalk.source s u v.
Proof.
 intros L J st P [F|[B T]];[exists u;left;auto|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (hit d st H T) as [q X].
 destruct (PipelineItlbValid.history _ _ _ _ q L J (PipelineItlbHit.selected d st q H X)) as (v&Last&W).
 exists v. exact (PtwLineHistory.source _ _ _ _ q v L (conj P (conj B (conj X Last))) W).
Qed.
Import PipelineFetchReport.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).

Hypothesis On:PtwLineRecords.enabled old=true.
Lemma correct t u m:FrontWalk.lookup env s j t u -> fast (fst(s u)) ->
 word old 235493=HumaPtwAccess.mode_code m ->
 PtwRefResult.valid (root old i) (child old i) m=negb (FetchValid.fault old i) /\
 (FetchValid.fault old i=false -> PipelineFetchPage.matches env s j).
Proof.
 intros Q F Mode.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ Prev N)) as R.
 pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as Ctx.
 unfold FrontContext.context in Ctx. injection Ctx as Sat M.
 destruct Q as (Path&(h&k&p&C&_)&_&Ready&Latest&[[Ub Bt] J]&V&_).
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Stq.on_trace _ _ _ _ Lu) as [d [H U]].
 assert (P:flag (fst(s u)) 177151=true).
 { apply (PipelineFetchValidBits.enabled _ _ H V). unfold PtwLineRecords.enabled. rewrite Sat,M. exact On. }
 destruct (source _ _ _ _ Lu Ub P F) as [v Y].
 destruct (PtwIwalk.route s d u v H Y) as [W [S0 X]].
 destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(lia) W) as [B [Z D]].
 destruct v as [|v];[lia|].
 pose proof (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) as Lv.
 destruct (PtwLookupAccess.result d (fst(s u)) _ _ _ _ m H U S0 V (eq_trans M Mode) Lv Z X) as [Fault Trans].
 destruct (PtwDelivered.history _ _ _ _ L h k t u C Latest) as [[VA [PP PF]] Eq].
 destruct (PtwRefRecords.captured _ _ _ _ L h k t u C Latest) as [X1 X0].
 destruct C as (Ft & Src & Origin & _).
 destruct (MatchFront.selected _ _ _ _ _ _ _ Prev Ft Src) as [[K M0] _].
 pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
 pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
 pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Origin) as Wt.
 destruct (PtwLookupValid.valid _ _ _ _ _ Lt Wt Latest) as [_ B0].
 split.
 - pose proof (PtwInputs.selected _ _ _ _ true L) as Upper.
   pose proof (PtwPhysical.selected _ _ _ _ L) as Lower.
   change (word (fst(s(S j))) 104445=root old i) in Upper.
   change (word (fst(s(S j))) 104515=child old i) in Lower.
   rewrite <-Upper,<-Lower,X1,X0,D.
   rewrite <-(PtwRefResult.check_result _ m (PtwAligned.aligned _ _ _ _ true Lv Z)),<-Fault,<-B0. exact (f_equal negb (eq_sym PF)).
 - intro Clear. assert (Clean:flag (fst(s t)) 159122=false) by exact (eq_trans (eq_sym PF) Clear).
   pose proof (PtwLookupValid.reply _ _ _ _ _ _ Lt Wt Latest Trans Clean) as Reply.
   assert (Pp:PtwPage.page old i=PtwPage.expected old i).
   { unfold old,i. rewrite Eq,D. exact (eq_trans PP Reply). }
   exact Pp.
Qed.
End Run.
End PipelineFetchHit.
