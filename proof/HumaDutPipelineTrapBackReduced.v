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
Module PipelineTrapReduced.
Lemma retain x y: Z.testbit (TrapPriority.masked x y) 11=true -> Z.testbit x 11=true.
Proof.
 unfold TrapPriority.masked,TrapPriority.clip,TrapPriority.sz,szBAnd,szNorm,szNormZ.
 cbn [zof szof snof]. rewrite !Z.max_id.
 rewrite Z.land_spec,!Z.mod_pow2_bits_low,Z.land_spec,!Z.mod_pow2_bits_low by lia.
 rewrite !andb_true_iff. tauto.
Qed.
Local Opaque TrapPriority.masked.
Lemma brk k p a b c: TrapPriority.select k p a b c=2048 -> k=10.
Proof.
 intro E. assert (B:Z.testbit (TrapPriority.select k p a b c) 11=true) by (rewrite E;reflexivity).
 unfold TrapPriority.select,TrapPriority.first in B.
 apply retain in B. apply retain in B. unfold TrapPriority.candidates,TrapPriority.pair in B.
 rewrite (part_bit _ _ 2 10 11 ltac:(lia) ltac:(lia)) in B.
 change (Z.testbit (parts (Z.b2z (k=?10)) (Z.b2z (k=?13)) 1 1) 1=true) in B.
 rewrite (part_bit _ _ 1 1 1 ltac:(lia) ltac:(lia)) in B. destruct (Z.eqb_spec k 10);[assumption|discriminate].
Qed.
Lemma breakpoint old:~PipelineTrapIllegal.rejected old 1048691.
Proof.
 intro R. apply R. split.
 - exists (NoWrite.Entry 209564 130 1048691 NoWrite.Full). vm_compute. repeat split;auto 100.
 - unfold PipelineTrapIllegal.permitted. auto.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let tag:=word old 89888.
Definition cause:=
 if tag=?64 then PipelineFetchReport.accepts old i=false else PipelineFetchReport.accepts old i=true /\
 if tag=?16 then StqProtocol.stores (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Store.permit old i=false
 else if tag=?32 then LoadHistory.loads (LoadHistory.key x)=true /\
   PipelineAccess.aligned env s j /\ PipelineSv32Load.permit old i=false
 else if tag=?128 then PipelineTrapIllegal.rejected old x
 else True.
Definition report:=PipelineTrapRouting.valid s j /\ PipelineTrapRouting.vector s j mod 4=0 /\
 (tag<>2048 -> EpcStep.even old) /\ cause /\ PipelineTrapBefore.value env s j /\ Seip.stable (env j) old.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma decoded br:tag=(if br:bool then 2048 else 2) -> x=PipelineTrapBackRaw.instruction br.
Proof.
 intro K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as (_&_&_&_&_&A).
 assert (B:flag old 58453=true) by exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) Y)))).
 destruct (A B) as [J _]. fold i in J.
 unfold tag in K. rewrite (TrapPriority.encoded d old H) in K.
 assert (D:RobFlags.kind old i=PipelineTrapBackRaw.kind br).
 { rewrite J. destruct br;[exact (brk _ _ _ _ _ K)|exact (PipelineEcallExclude.cases _ _ _ _ _ K)]. }
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as NZ. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as R.
 unfold x,old in *. destruct j as [|k];[contradiction|].
 exact (PipelineTrapBackDecoder.selected br _ _ _ _ _ P R D).
Qed.
Lemma derive:PipelineTrapBefore.cause env s j <-> cause.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ P) G (proj1 (proj2 E))) as M.
 destruct (ModeNextTrap.possible d old H I Y M) as [A B].
 pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as R.
 change (0<=TrapLogic.mode old<4) in R.
 unfold PipelineTrapBefore.cause,cause. fold old i x tag. fold tag in A,B.
 destruct (Z.eqb_spec tag 64) as [F|F];[reflexivity|].
 destruct (Z.eqb_spec tag 2) as [C|C].
 - pose proof (decoded false C) as X. change (x=115) in X.
   assert (D:TrapLogic.mode old=0 \/ TrapLogic.mode old=1 \/ TrapLogic.mode old=3) by (specialize (B C);lia).
   rewrite C. cbn [Z.eqb Pos.eqb]. tauto.
 - destruct (Z.eqb_spec tag 16) as [J|J];[reflexivity|].
   destruct (Z.eqb_spec tag 32) as [K|K];[reflexivity|].
   destruct (Z.eqb_spec tag 128) as [U|U].
   + assert (V:PipelineTrapIllegal.rejected old x -> x<>1048691) by (intros Z Q;rewrite Q in Z;exact (breakpoint old Z)).
     tauto.
   + assert (V:tag=2048) by (cbn [In] in A;intuition congruence).
     pose proof (decoded true V) as X. change (x=1048691) in X. tauto.
Qed.
Theorem exact:PipelineTrapBefore.report env s j <-> report.
Proof.
 rewrite (PipelineTrapRouting.exact _ _ _ _ L E I Y G).
 unfold PipelineTrapRouting.report,report. rewrite derive. reflexivity.
Qed.
End Step.
End PipelineTrapReduced.
