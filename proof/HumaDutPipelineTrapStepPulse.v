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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapFields HumaDutModeNextRef HumaDutModeNextTrap HumaDutStatusRef HumaDutStatusDut HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineTrapStatus HumaDutPipelineTrapEvent HumaDutPipelineTrapTarget HumaDutTrapNextAdmits
 HumaDutTrapNextEpc HumaDutTrapNextReplay HumaDutPipelineSeipPassive HumaDutCsrPathExact HumaDutModeNextCause
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement HumaDutWalkNextMode HumaDutFenceNextFetch
 HumaDutMatchRobPath HumaDutStqFastTypeQNoA HumaDutSequential HumaDutCsrNormalPins.
From Huma Require Import HumaDutPipelineTrapCheck HumaDutPipelineTrapCause
 HumaDutPipelineTrapFault HumaDutPipelineIrqAdmits HumaDutTrapLogic HumaDutTrapCases.
From Huma Require Import HumaDutPipelineTrapDetail.
From Huma Require Import HumaDutPipelineTrapDecision HumaDutKnownMismatch HumaDutPipelineTrapValue HumaDutFtqPcRead HumaDutEpcStep.
From Huma Require Import HumaDutPipelineTrapSimple HumaDutPipelineDataEffective
 HumaDutPipelineEcallExclude HumaDutPipelineTrapAddress HumaDutPipelineTrapFault
 HumaDutLoadDecode HumaDutEdgeRetire HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineTrapReport HumaDutPipelineDataCause HumaDutPipelineEcallCause
 HumaDutPipelineTrapOrigin HumaDutPipelineTrapDecode HumaDutPipelineFetchReport HumaDutPipelineZicsrPermit
 HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutLoadHistory HumaDutStqProtocol HumaDutFaultFetch HumaDutPipelineTrapFence.
From Huma Require Import HumaDutPipelineTrapIllegal.
From Huma Require Import HumaDutPipelineEventBefore HumaDutSeip.
From Huma Require Import HumaDutPipelineTrapBefore HumaDutPc HumaDutModeNextDut.
From Huma Require Import HumaDutPipelineTrapBackDecoder HumaDutPipelineTrapBackRaw HumaDutPipelineTrapRouting
 HumaDutRobDone HumaDutTrapPriority HumaDutNoWrite HumaDutFaultLegal HumaDutPipelineOperandDecode
 HumaDutCsrPathCommit HumaDutRobFlags.
From Huma Require Import HumaDutPipelineTrapBackReduced HumaDutPipelineTrapDecoder
 HumaDutPipelineFtqFault HumaDutMatchDiagJoint HumaDutMatchDiagField HumaDutMatchDiagTrace
 HumaDutMatchDiagVa HumaDutWalkNextBareFtq HumaDutFetchValid HumaDutMatchDiag HumaDutStqWrite
 HumaDutStqFastTypePf HumaDutStqFastTypeQNoAVector HumaDutStqFastTypeLink
 HumaDutPipelineRob HumaDutRobDonePhysical HumaDutDest.
Module PipelineTrapStepPulse.
Definition check tag p :=
 negb ((tag=?64) || (tag=?128) || (tag=?2048)) ||
 Bool.eqb (tag=?64) (Z.testbit p 2).
Definition related k p ill flush := check (TrapPriority.select k p ill false flush) p.
Definition checked k p:=TrapCases.all (fun b=>TrapCases.all (related k p b)).
Lemma table : forallb (fun k=>forallb (fun p=>checked (Z.of_nat k) (Z.of_nat p))
 (seq 0 8)) (seq 0 32)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque related.
Lemma check_bound k p:0<=k<32 -> 0<=p<8 -> checked k p=true.
Proof.
 intros K P. pose proof (proj1 (forallb_forall _ _) table (Z.to_nat k) (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
 pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p) (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
 rewrite !Z2Nat.id in Y by lia. exact Y.
Qed.
Lemma rows k p ill flush:0<=k<32 -> 0<=p<8 -> related k p ill flush=true.
Proof.
 intros K P. exact (TrapCases.all_apply _ (TrapCases.all_apply _ (check_bound _ _ K P) ill) flush).
Qed.
Local Transparent related.
Local Opaque TrapPriority.select.
Section Event.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Let P:=DutEdge.previous _ _ _ _ L.
Let B:=(proj1 (Slots.on_trace _ _ _ _ L)).
Lemma first : i=O.
Proof.
 destruct (RobDone.event _ _ _ _ _ L E) as (_&_&_&_&_&A).
 assert (R:flag old 58453=true) by exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) Y)))).
 exact (proj1 (A R)).
Qed.
Lemma observed_fault:FetchValid.fault old i=RobFlags.on old i 15.
Proof.
 pose proof (proj1 (MatchDiagJoint.reduction _ _ _ _ i 3 P B ltac:(lia))
    (PipelineFtqFault.ports _ _ _ _ P N i B 3%nat ltac:(lia)) (proj2 E)) as D.
 pose proof (WalkFtq.history _ _ _ _ L MatchDiagField.Fault) as F.
 rewrite (proj1 (proj2 (proj2 (WalkFtq.taps old i B)))).
 change (pick old 1 (MatchDiag.field i 394)=MatchDiagTrace.view (MatchDiagJoint.selected s j i) MatchDiagField.Fault) in F.
 rewrite F,D. reflexivity.
Qed.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma call:tag=2 -> RobFlags.on old i 15=false.
Proof.
 intro K.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (PipelineTrapReduced.decoded _ _ _ _ L E I Y G false K) as X. change (x=115) in X.
 unfold tag in K. rewrite (TrapPriority.encoded d old H) in K.
 pose proof (PipelineEcallExclude.cases _ _ _ _ _ K) as A.
 assert (T:RobFlags.kind old i=9) by (rewrite first;exact A).
 pose proof (PipelineRob.row _ _ _ _ (RobPhysical.index old i) StqFastTypeQNoA.obey StqFastTypeQNoA.zero (StqFastTypeQNoA.sent init env s) P) as V.
 change (StqFastTypeQNoA.safe x (StqFastTypeLink.kind (GprOrigin.source s j i)) (StqFastTypeQNoA.blocked (GprOrigin.source s j i))) in V.
 rewrite X in V. specialize (V ltac:(unfold StqFastTypeQNoAVector.other;split;discriminate)).
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as NZ. unfold old in *.
 destruct j as [|k];[contradiction|]. rewrite (PipelineTrapDecoder.kind _ _ _ _ i P B) in T. rewrite T in V.
 change ((StqWrite.cut (word (fst(s(S k))) (Dest.row i)) 15 1=?1)=false).
 rewrite (StqFastTypePf.read _ _ _ _ i P B).
 unfold StqFastTypePf.blocked,StqFastTypeQNoA.blocked in *.
 destruct (Z.eqb_spec (StqWrite.cut (GprOrigin.source s (S k) i) 8 1) 0) as [U|U].
 - rewrite U. reflexivity.
 - exfalso. specialize (proj2 V (proj2 (Z.eqb_neq _ _) U)). discriminate.
Qed.
Lemma fault : tag<>16 -> tag<>32 -> FetchValid.fault old i=(tag=?64).
Proof.
 intros R S0. rewrite observed_fault.
 destruct (Z.eq_dec tag 2) as [Z|Z];[rewrite (call Z),Z;reflexivity|].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ P) G (proj1 (proj2 E))) as M.
 destruct (ModeNextTrap.possible d old H I Y M) as [A _].
 assert (U:tag<>0) by (fold tag in A;cbn [In] in A;intuition congruence).
 pose proof (rows (RobFlags.kind old O) (TrapPriority.pages old) (RobFlags.on old O 12) (flag old 89879)
   (proj1 (good_tap _ _ H 5 (RobFlags.row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
   (proj1 (good_tap _ _ H 3 TrapPriority.triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as D.
 unfold related in D. rewrite <-I,<- (TrapPriority.encoded d old H) in D. unfold check in D. rewrite TrapAgreement.page_slice in D by lia.
 fold tag in D. assert (Hit:(tag=?64) || (tag=?128) || (tag=?2048)=true).
 { rewrite !orb_true_iff,!Z.eqb_eq. fold tag in A. cbn [In] in A;intuition congruence. }
 rewrite Hit in D. rewrite first. symmetry. exact (proj1 (Bool.eqb_true_iff _ _) D).
Qed.
End Event.
End PipelineTrapStepPulse.
