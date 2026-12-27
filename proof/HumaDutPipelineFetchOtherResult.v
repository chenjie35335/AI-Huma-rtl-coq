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
From Huma Require Import HumaDutPipelineFetchOtherPerm.
Module PipelineFetchOtherResult.
Import PipelineFetchHit PipelineFetchReport PipelineFetchOtherPerm.
Definition valid x y := PtwRefResult.valid x y HumaPtwAccess.User || PtwRefResult.valid x y HumaPtwAccess.Supervisor.
Lemma check_result src : let z:=PtwAligned.packet src true in
  PtwAligned.consistent z (PtwTags.stored_r src true) (PtwTags.stored_v src true) ->
  negb (expected2 src)=valid (bitSlice z 65 97) (bitSlice z 0 32).
Proof.
 intros z H. unfold valid,expected2. unfold z.
 rewrite <-(PtwRefResult.check_result _ _ H),<-(PtwRefResult.check_result _ HumaPtwAccess.Supervisor H). apply negb_andb.
Qed.

Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).

Hypothesis On:PtwLineRecords.enabled old=true.
Theorem correct:
 other old ->
 valid (root old i) (child old i)=negb (FetchValid.fault old i) /\
 (FetchValid.fault old i=false -> PipelineFetchPage.matches env s j).
Proof.
 intro Mode.
 destruct (PipelineFetchHitTail.exists_lookup _ _ _ _ L E N0) as (t&u&Q).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as Ctx.
 unfold FrontContext.context in Ctx. injection Ctx as Sat M.
 destruct Q as (Path&(h&k&p&C&_)&_&Ready&Latest&[[Ub Bt] J]&V&_).
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Stq.on_trace _ _ _ _ Lu) as [d [H U]].
 assert (P:flag (fst(s u)) 177151=true).
 { apply (PipelineFetchValidBits.enabled _ _ H V). unfold PtwLineRecords.enabled. rewrite Sat,M. exact On. }
 destruct (PtwDelivered.history _ _ _ _ L h k t u C Latest) as [[VA [PP PF]] Eq].
 destruct (PtwRefRecords.captured _ _ _ _ L h k t u C Latest) as [X1 X0].
 destruct C as (Ft & Src & Origin & _).
 destruct (MatchFront.selected _ _ _ _ _ _ _ Prev Ft Src) as [[K M0] _].
 pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
 pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
 pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Origin) as Wt.
 destruct (PtwLookupValid.valid _ _ _ _ _ Lt Wt Latest) as [Done B0].
 assert (Om:other (fst(s u))) by (unfold other;rewrite M;exact Mode).
 assert (Fast:fast (fst(s u)) ->
  valid (root old i) (child old i)=negb (FetchValid.fault old i) /\
    (FetchValid.fault old i=false -> PipelineFetchPage.matches env s j)).
 { intro F.
   destruct (source _ _ _ _ Lu Ub P F) as [v Y].
   destruct (PtwIwalk.route s d u v H Y) as [W [S0 X]].
   destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(lia) W) as [B [Z D]].
   destruct v as [|v];[lia|].
   pose proof (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) as Lv.
   destruct (PipelineFetchOtherPerm.lookup d (fst(s u)) _ _ _ _ H U S0 V Om Lv Z X) as [Fault Trans].
   split.
   - pose proof (PtwInputs.selected _ _ _ _ true L) as Upper.
     pose proof (PtwPhysical.selected _ _ _ _ L) as Lower.
     change (word (fst(s(S j))) 104445=root old i) in Upper.
     change (word (fst(s(S j))) 104515=child old i) in Lower.
     rewrite <-Upper,<-Lower,X1,X0,D.
     rewrite <-(check_result _ (PtwAligned.aligned _ _ _ _ true Lv Z)),<-Fault,<-B0. exact (f_equal negb (eq_sym PF)).
   - intro Clear. assert (Clean:flag (fst(s t)) 159122=false) by exact (eq_trans (eq_sym PF) Clear).
     pose proof (PtwLookupValid.reply _ _ _ _ _ _ Lt Wt Latest Trans Clean) as Reply.
     assert (Pp:PtwPage.page old i=PtwPage.expected old i).
     { unfold old,i. rewrite Eq,D. exact (eq_trans PP Reply). }
     exact Pp. }
 destruct (flag (fst(s u)) 160006) eqn:A;[apply Fast;left;exact A|].
 destruct (flag (fst(s u)) 177152) eqn:B.
 2:{ apply Fast. right. split;[exact B|]. destruct (PipelineFetchMiss.route d _ H U P Done);congruence. }
 assert (Y:flag (fst(s u)) 329870=true).
 { pose proof (CsrIrq.lor _ _ H 177152 393 171 160006 329870 _ _ ltac:(vm_compute;reflexivity)
     (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto))
     (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as X.
   rewrite (ReadRoute.bit_value _ _ _ _ X),A in B. exact B. }
 assert (Pass:PtwDirect.bypassed (fst(s u))=true) by (unfold PtwDirect.bypassed;rewrite P,B;reflexivity).
 destruct (PtwBypass.lookup _ _ _ _ Lu Pass) as [Z D].
 destruct (PipelineFetchSlowFault.status _ _ H U P Done Y) as [Hit Status].
 destruct u as [|u];[lia|].
 pose proof (eq_trans Status (PipelineFetchOtherPerm.result _ _ _ _ Lu Z Om)) as Fault.
 assert (Trans:PtwLookupRecords.translated (fst(s(S u))) (PtwAligned.packet (fst(s(S u))) true)).
 { intro OK. rewrite Status in OK.
   rewrite (PipelineFetchSlowAddress.formula _ _ H U (PipelineFetchSlowPath.conditions _ _ H U Y) Hit OK).
   destruct (PtwResult.response_spec _ _ _ _ true Lu Z) as [[Bad _]|(_&_&Page&_&Level)].
   - unfold expected2,PtwAccess.expected in Fault. rewrite Bad in Fault. change (flag (fst(s(S u))) 160122=true) in Fault. congruence.
   - change (PtwPayload.saved (fst(s(S u))) true PtwPayload.Page) with (word (fst(s(S u))) 271561) in Page.
     change (PtwPayload.saved (fst(s(S u))) true PtwPayload.Level) with (word (fst(s(S u))) 271562) in Level.
     unfold PipelineFetchSlowBits.level,flag. rewrite Page,Level.
     assert (K0:forall b:bool,(Z.b2z b=?1)=b) by (intros [];reflexivity). rewrite K0.
     exact (PtwTranslated.shape _ _ _ _ (PtwAligned.aligned _ _ _ _ true Lu Z)). }
 split.
 - pose proof (PtwInputs.selected _ _ _ _ true L) as Upper.
   pose proof (PtwPhysical.selected _ _ _ _ L) as Lower.
   change (word (fst(s(S j))) 104445=root old i) in Upper.
   change (word (fst(s(S j))) 104515=child old i) in Lower.
   rewrite <-Upper,<-Lower,X1,X0,D.
   rewrite <-(check_result _ (PtwAligned.aligned _ _ _ _ true Lu Z)),<-Fault,<-B0. exact (f_equal negb (eq_sym PF)).
 - intro Clear. assert (Clean:flag (fst(s t)) 159122=false) by exact (eq_trans (eq_sym PF) Clear).
   pose proof (PtwLookupValid.reply _ _ _ _ _ _ Lt Wt Latest Trans Clean) as Reply.
   assert (Pp:PtwPage.page old i=PtwPage.expected old i).
   { unfold old,i. rewrite Eq,D. exact (eq_trans PP Reply). }
   exact Pp.
Qed.
End Run.
End PipelineFetchOtherResult.
