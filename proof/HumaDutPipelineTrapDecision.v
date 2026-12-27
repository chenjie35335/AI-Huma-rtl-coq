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
Module PipelineTrapDecision.
Local Open Scope Z_scope.
Definition machine old :=
 TrapLogic.mode old=3 -> ModeNextTrap.bypass (word old 89888)=true ->
 TrapCases.fired (word old 235492) (ModeNextTrap.cause old)=false.
Definition selected old:=PipelineTrapCause.code (word old 89888) (TrapLogic.mode old) (word old 235492).
Definition decision old st:=
 ~PipelineIrqAdmits.missed old /\ machine old /\
 (ModeNextCause.exception st<>0 \/ flag st 215646=true).
Lemma align d h old st:observed d old -> observed h st ->
 selected old=ModeNextCause.exception st ->
 (ModeNextTrap.aligned old st <-> machine old).
Proof.
 intros H J C. unfold ModeNextTrap.aligned,machine. cbv zeta.
 assert (R:0<=TrapLogic.mode old<4) by exact
   (proj1 (PhysicalPc.get d old H 235493 2 848 852 ltac:(vm_compute;auto))).
 destruct (TrapLogic.mode old <? 3) eqn:B.
 - apply Z.ltb_lt in B. rewrite (ModeNextCause.reference _ _ J),<-C.
   unfold selected,PipelineTrapCause.code. rewrite (proj2 (Z.eqb_neq _ _) (ltac:(lia):TrapLogic.mode old<>3)),!andb_false_r.
   cbn [andb]. split;[intros _ V;lia|intro;reflexivity].
 - apply Z.ltb_ge in B. split;[auto|intro U;apply U;lia].
Qed.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis S0:CsrIrq.synchronous old=true.
Hypothesis G:DutTrace.guarded old (nth 113 assert_ports (0,0)).
Lemma exact:IrqVector.code old=ModeNextCause.exception st ->
 (PipelineTrapCheck.control env s j <-> decision old st /\ PipelineTrapTarget.direct s j).
Proof.
 intro C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [h J].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ P) G (proj1 (proj2 E))) as M.
 pose proof (PipelineTrapCause.result d old H (proj2 (IrqWindow.event _ _ _ _ _ L E)) I S0 M) as X.
 rewrite X in C.
 pose proof (proj1 (TrapNextReplay.diagnostic _ _ _ _ P) G (proj1 (proj2 E))) as F.
 unfold PipelineTrapCheck.control,decision. cbv zeta.
 rewrite F,<-(TrapNextAdmits.presence_iff _ _ _ _ _ L E),(IrqExact.presence_iff _ _ _ _ _ L E),
  PipelineIrqAdmits.exact,(align _ _ _ _ H J C),(PipelineTrapFault.exact _ _ J).
 tauto.
Qed.
Definition report:=decision old st /\ PipelineTrapTarget.direct s j /\ PipelineTrapDetail.conditions env s j i.
Theorem reduce:
 (PipelineTrapCheck.control env s j /\ PipelineTrapCheck.fields env s j i <-> report).
Proof.
 unfold report. split.
 - intros [Z X]. destruct (proj1 (exact (proj1 (proj2 X))) Z) as [D A].
   exact (conj D (conj A (proj1 (PipelineTrapDetail.fields _ _ _ _ L E I S0 Z) X))).
 - intros [D [A X]].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) G (proj1 (proj2 E))) as M.
   pose proof (PipelineTrapCause.result d old H (proj2 (IrqWindow.event _ _ _ _ _ L E)) I S0 M) as B.
   pose proof (proj2 (exact (eq_trans B (proj1 (proj2 X)))) (conj D A)) as Z.
   exact (conj Z (proj2 (PipelineTrapDetail.fields _ _ _ _ L E I S0 Z) X)).
Qed.
End Step.
End PipelineTrapDecision.
