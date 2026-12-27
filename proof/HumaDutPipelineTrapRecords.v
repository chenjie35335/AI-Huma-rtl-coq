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
From Huma Require Import HumaDutPipelineTrapBefore HumaDutPipelineWalkReport HumaDutPipelineWalkRequest
 HumaDutPipelineFetchFault HumaDutPipelineFetchExact HumaDutPipelineDataExact HumaDutPipelineTrapDecode
 HumaDutPtwNextLineRecords HumaDutLdOther HumaDutLdClass HumaDutPipelineSv32Load HumaDutPipelineSv32Store HumaDutStqStaMode.
Module PipelineTrapRecords.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let ok:=PipelineFetchReport.accepts old i.
Let tag:=word old 89888.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis M:~PipelineIrqAdmits.missed old.
Let irq:=PipelineTrapBefore.irq _ _ _ _ L E I M.
Let req:=PipelineWalkRequest.request old i x (PipelineDataEffective.address env s j).
Lemma request:PipelineTrapBefore.cause env s j -> (req <-> tag=16 \/ tag=32).
Proof.
 unfold PipelineTrapBefore.cause. fold old i x ok tag.
 unfold req,PipelineWalkRequest.request;cbv zeta;fold ok.
 destruct (Z.eqb_spec tag 64) as [F|F].
 { intros B;split;[intros [Y _];rewrite B in Y;discriminate|lia]. }
 intros [Y C]. destruct (Z.eqb_spec tag 2) as [A|A].
 { destruct C as [C _]. split;[|lia]. intros [_ [K _]]. rewrite C in K. vm_compute in K. intuition discriminate. }
 destruct (Z.eqb_spec tag 16) as [G|G].
 { destruct C as (K&W&P). unfold PipelineSv32Store.permit in P.
   destruct (StqStaMode.direct old);[discriminate|]. split;[lia|intros _;exact (conj Y (conj (or_introl K) (conj eq_refl W)))]. }
 destruct (Z.eqb_spec tag 32) as [H|H].
 { destruct C as (K&W&P). unfold PipelineSv32Load.permit in P.
   destruct (StqStaMode.direct old);[discriminate|]. split;[lia|intros _;exact (conj Y (conj (or_intror K) (conj eq_refl W)))]. }
 split;[|lia]. intros [_ [K _]]. exfalso.
 destruct (tag=?128).
 2:{ rewrite C in K. vm_compute in K. intuition discriminate. }
 pose proof (proj2 (PipelineTrapIllegal.exact _ _ _ _ L E N irq) (conj Y C)) as D.
 pose proof (proj2 (proj2 (proj2 (proj1 (PipelineTrapDecode.two st) D)))) as U.
 pose proof (proj1 (proj2 (PipelineTrapDecode.pins _ _ _ _ L E N irq))) as V.
 destruct (PipelineDataCause.fields _ _ _ _ L E N (eq_trans V Y)) as (S0&R&_).
 assert (W:LdClass.memory st) by (unfold LdClass.memory,st;rewrite S0,R;apply or_comm;exact K).
 destruct (Frame.at_edge _ _ _ _ L) as [d O].
 pose proof (ReadRoute.bit_value d st _ _ (proj1 (LdOther.excluded d st O W))) as Z0.
 congruence.
Qed.
Definition report:=
 (if tag=?64 then PipelineFetchFault.report old i
  else PtwLineRecords.enabled old=true -> PipelineFetchExact.report old i) /\
 (tag=16 \/ tag=32 -> PipelineDataExact.report old i (PipelineDataEffective.address env s j)).
Theorem exact:PipelineTrapBefore.report env s j ->
 (PipelineWalkReport.report env s j <-> report).
Proof.
 intros (_&_&_&_&C&_). pose proof (request C) as R.
 unfold PipelineWalkReport.report,report. fold old i x req.
 rewrite R.
 unfold PipelineFetchFault.translated_record. unfold PipelineTrapBefore.cause in C. fold old i ok tag in C. fold ok.
 destruct (tag=?64).
 - rewrite C. assert (B:PtwLineRecords.enabled old=true).
   { unfold ok,PipelineFetchReport.accepts in C. cbv zeta in C.
     destruct (PtwLineRecords.enabled old);[reflexivity|discriminate]. }
   split;[intros [W D];exact (conj (W B) D)|intros [W D];exact (conj (fun _=>W) D)].
 - rewrite (proj1 C). reflexivity.
Qed.
End Step.
End PipelineTrapRecords.
