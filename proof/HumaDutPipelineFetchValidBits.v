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
Module PipelineFetchValidBits.
Import WalkBare PipelineFetchReport PipelineFetchExact.
Lemma enabled d st:observed d st -> flag st 160114=true ->
 PtwLineRecords.enabled st=true -> flag st 177151=true.
Proof.
 intros H V En.
  assert (P : PhysicalGuard.read d st 159993 (word st 235493 =? 3)).
  { apply (compute _ _ H 159993 1 8 898 (VExprBinOp VBinEq (node 235493) (RV.lit 2 3)) _
      ltac:(vm_compute;reflexivity)).
    destruct (PhysicalPc.get d st H 235493 2 848 852 ltac:(vm_compute;auto)) as [K X].
    unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in X. rewrite X.
    assert (word st 235493=0 \/ word st 235493=1 \/ word st 235493=2 \/ word st 235493=3)
      as [-> | [-> | [-> | ->]]] by lia;reflexivity. }
  assert (S : PhysicalGuard.read d st 159994 (negb (pick st 1 satp =? 1))).
  { apply (compute _ _ H 159994 1 8 931 (VExprUniOp VUniNot (tap_expr 1 satp)) _
      ltac:(vm_compute;reflexivity)).
    pose proof (RobFlags.bit_at _ _ H satp ltac:(vm_compute;repeat constructor;discriminate)) as X.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in X.
    rewrite X. destruct (pick st 1 satp =? 1);reflexivity. }
  pose proof (CsrIrq.lor _ _ H 159995 32 444 159993 159994 _ _ ltac:(vm_compute;reflexivity) P S) as A.

 unfold PtwLineRecords.enabled in En. apply andb_true_iff in En as [K T].
 change ((pick st 1 satp=?1)=true) in K. apply Z.ltb_lt in T.
 rewrite K,(proj2 (Z.eqb_neq (word st 235493) 3) ltac:(lia)) in A.
 pose proof (WalkIdle.inv _ _ H 177150 94 728 159995 _ ltac:(vm_compute;reflexivity) A) as M.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 177151 360 599 160114 177150 _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) M)),V. reflexivity.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Theorem linked (On:PtwLineRecords.enabled old=true) (NZ:~PtwRecords.fetch_link (WalkNext.fetch old i) 0):
 exists v,(0<v<=j)%nat /\
 PtwRecords.fetch_link (WalkNext.fetch old i) (PtwAligned.packet (fst(s v)) true) /\
 PtwValid.ready (fst(s v)) PtwValid.inst_c=true.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ Prev N)) as R.
 destruct (FrontWalk.reached _ _ _ _ L (FrontRetired.initialized _ _ _ _ _ Prev R)) as (t&u&Q).
 pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as C.
 unfold FrontContext.context in C. injection C as Sat Mode.
 destruct Q as (_&_&_&_&_&[[Ub T] J]&V&Link).
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Frame.at_edge _ _ _ _ Lu) as [d H].
 assert (P:flag (fst(s u)) 177151=true).
 { apply (enabled _ _ H V). unfold PtwLineRecords.enabled. rewrite Sat,Mode. exact On. }
 assert (S:exists v,PtwItlb.source s u v).
 { destruct (flag (fst(s u)) 177152) eqn:B.
   - exists u. left. split;[unfold PtwDirect.bypassed;rewrite P,B;reflexivity|reflexivity].
   - destruct (PtwRows.hit (fst(s u))) as [q|] eqn:D.
     + destruct (PipelineItlbValid.history _ _ _ _ q Lu Ub (PipelineItlbHit.selected d _ q H D)) as (v&Last&_).
       exists v. right. exists q. exact (conj P (conj B (conj D Last))).
     + pose proof (PtwRows.cached _ _ _ _ Lu P B) as Z. rewrite D in Z.
       rewrite Z in Link. exact (False_rect _ (NZ Link)). }
 destruct S as [v X].
 destruct (PtwItlb.delivered _ _ _ _ L u v ltac:(lia) X) as (A&B&G).
 exists v. split;[lia|]. split;[rewrite <-G;exact Link|exact B].
Qed.
Theorem origin (On:PtwLineRecords.enabled old=true) (NZ:root old i<>0):
 exists v,(0<v<=j)%nat /\
 PtwRecords.fetch_link (WalkNext.fetch old i) (PtwAligned.packet (fst(s v)) true) /\
 PtwValid.ready (fst(s v)) PtwValid.inst_c=true.
Proof.
 apply (linked On). intros (_&_&_&_&Y). exact (NZ Y).
Qed.
Lemma levels (On:PtwLineRecords.enabled old=true) (NZ:root old i<>0):
 WalkNext.iv old i true=true /\
 (HumaWalkChecker.dut_descend (root old i)=true -> WalkNext.iv old i false=true).
Proof.
 destruct (origin On NZ) as ([|v]&B&(U&D&_&_&Y)&G);[lia|].
 destruct (PtwAligned.aligned _ _ _ _ true (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) G) as (X&_&K&_).
 split.
 - change ((bitSlice (WalkNext.fetch old i) 129 130=?1)=true). rewrite U,X. reflexivity.
 - change (root old i=PtwObserved.pte (PtwAligned.packet (fst(s(S v))) true)) in Y.
   rewrite Y. intro W. change ((bitSlice (WalkNext.fetch old i) 128 129=?1)=true).
   rewrite D,K,W. reflexivity.
Qed.
Definition addresses:=
 bitSlice (WalkNext.fetch old i) 96 128=PipelineFetchExact.upper old i /\
 (PtwRefFault.table (root old i)=true ->
   bitSlice (WalkNext.fetch old i) 64 96=PipelineFetchExact.lower old i).
Definition fetch:=PtwLineRecords.enabled old=true ->
 PipelineFetchReport.accepts old i=true /\ addresses /\
 WalkPa.physical old i=PipelineFetchExact.translated old i.
Lemma valid (On:PtwLineRecords.enabled old=true) (A:PipelineFetchReport.accepts old i=true):
 PipelineTrapStepRecords.levels old i <-> addresses.
Proof.
 assert (NZ:root old i<>0).
 { unfold PipelineFetchReport.accepts in A. rewrite On in A. intro X. rewrite X in A. discriminate A. }
 destruct (levels On NZ) as [U D].
 unfold PipelineTrapStepRecords.levels,addresses. split.
 - intros (_&P&Q). exact (conj P (fun T=>proj2 (Q T))).
 - intros [P Q]. split;[exact U|]. split;[exact P|].
   intro T. split;[apply D|exact (Q T)].
   unfold PtwRefFault.table in T. rewrite !andb_true_iff in T. tauto.
Qed.
Definition tail:=if LdEnable.trap old then True else fetch /\ PipelineMajorRetired.data env s j.
Theorem exact:PipelineFetchClean.tail env s j <-> tail.
Proof.
 unfold PipelineFetchClean.tail,tail,PipelineFetchClean.fetch,fetch. fold old i.
 destruct (LdEnable.trap old);[reflexivity|].
 split.
 - intros [H D]. split;[|exact D]. intro W. destruct (H W) as (A&B&C).
   exact (conj A (conj (proj1 (valid W A) B) C)).
 - intros [H D]. split;[|exact D]. intro W. destruct (H W) as (A&B&C).
   exact (conj A (conj (proj2 (valid W A) B) C)).
Qed.
End Run.
End PipelineFetchValidBits.
