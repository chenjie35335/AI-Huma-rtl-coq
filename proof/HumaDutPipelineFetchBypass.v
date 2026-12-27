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
Module PipelineFetchBypass.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot(env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Off:PtwLineRecords.enabled old=false.
Lemma bypass t u:FrontWalk.lookup env s j t u -> WalkBare.bypass (fst(s u)).
Proof.
 intro Q. pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as C.
 unfold FrontContext.context in C. injection C as Sat Mode.
 unfold WalkBare.bypass,WalkBare.satp. cbn [pick key offset]. fold old in Sat,Mode. rewrite Sat,Mode.
 pose proof Off as X. unfold PtwLineRecords.enabled in X. apply andb_false_iff in X as [X|X];[right;exact X|left].
 apply Z.ltb_ge in X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (PhysicalPc.get d old H 235493 2 848 852 ltac:(vm_compute;auto))) as Range.
 change (0<=word old 235493<4) in Range. lia.
Qed.
Theorem records:PipelineFetchExact.records old st i.
Proof.
 assert (I:WalkGate.enabled_i st=false) by exact (eq_trans (proj2 (proj2 (PtwLineRecords.capture _ _ _ _ L))) Off).
 unfold PipelineFetchExact.records,WalkGate.ask_i0. rewrite I. split;[discriminate|]. split;[discriminate|].
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ Prev N)) as R.
 destruct (FrontWalk.reached _ _ _ _ L (FrontRetired.initialized _ _ _ _ _ Prev R)) as (t&u&Q).
 pose proof (bypass t u Q) as O.
 destruct Q as (Path&(h&k&p&C&_)&_&Ready&Latest&[[Ub T] J]&V&_).
 assert (A:FrontWalk.nop_valid env s j t) by (intros _;right;exact (proj2 (FrontRetired.reduce _ _ _ _ _ Prev R))).
 pose proof (WalkIqRoute.guards _ _ _ _ L t Path (Ready A)) as G.
 destruct (PtwDelivered.history _ _ _ _ L h k t u C Latest) as [[VA [P X]] Y].
 destruct C as (F & Src & Origin & _).
 destruct (MatchFront.selected _ _ _ _ _ _ _ Prev F Src) as [[K M] Z].
 pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
 pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
 pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Origin) as W.
 destruct (PtwLookupValid.valid _ _ _ _ _ Lt W Latest) as [_ B].
 destruct (Frame.at_edge _ _ _ _ (PtwPair.earlier _ _ _ _ L u ltac:(lia))) as [a H0].
 destruct (WalkBare.response a (fst(s u)) H0 V O) as [P0 [F0 _]].
 apply (PtwPage.result _ _ _ _ L E G).
 - change (negb (FetchValid.fault old i)=WalkGate.ok st).
   unfold WalkGate.ok. rewrite I. exact (f_equal negb (eq_trans X (eq_trans B F0))).
 - intros _. destruct (PtwLookup.delivered _ _ _ _ _ Lt W Latest) as [X0 Y0].
   change (PtwPage.page old i=if WalkGate.enabled_i st then PtwPage.expected old i else bitSlice (WalkPa.base old i) 12 32).
   rewrite I. exact (eq_trans P (eq_trans Y0 (eq_trans P0 (eq_trans (PtwLookupRecords.tag _ _ H0)
      (f_equal (fun v=>bitSlice v 12 32) (eq_sym (eq_trans VA X0))))))).
Qed.
End Run.
End PipelineFetchBypass.
