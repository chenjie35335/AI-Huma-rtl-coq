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
Module PipelineTrapSimple.
Local Open Scope Z_scope.
(* M-mode delegation ignores unrelated bits, including the ECALL mask.
   The ECALL cause encoder separately consults MEDELEG[8]. *)
Definition mdeleg old:=TrapLogic.mode old=3 /\ KnownMismatch.machine old.
Definition ecall old:=word old 89888=2 /\ TrapLogic.mode old=3 /\ TrapCases.fired (word old 235492) 8=true.
Lemma machine old : PipelineTrapDecision.machine old <-> ~mdeleg old.
Proof.
 unfold PipelineTrapDecision.machine,mdeleg,KnownMismatch.machine. split.
 - intros H [M [B F]]. specialize (H M B). congruence.
 - intros H M B. apply not_true_iff_false. intro F. exact (H (conj M (conj B F))).
Qed.
Lemma bits old : mdeleg old <->
 let x:=word old 89888 in let f:=TrapCases.fired (word old 235492) in
 TrapLogic.mode old=3 /\
 ((x=16 /\ f 15=true) \/ (x=32 /\ f 13=true) \/ (x=64 /\ f 12=true) \/ (x=128 /\ f 2=true)).
Proof.
 unfold mdeleg,KnownMismatch.machine,ModeNextTrap.bypass,ModeNextTrap.cause.
 rewrite !orb_true_iff,!Z.eqb_eq. cbv zeta. split.
 - intros [M [K F]]. split;[exact M|]. destruct K as [[[K|K]|K]|K];rewrite K in F |- *;
     cbn [ModeNextTrap.code Z.eqb Pos.eqb] in F;tauto.
 - intros [M X]. split;[exact M|]. destruct X as [[K F]|[[K F]|[[K F]|[K F]]]];rewrite K;split;first [tauto|exact F].
Qed.
Lemma expected old:ModeNextTrap.cause old<>0.
Proof.
 unfold ModeNextTrap.cause,ModeNextTrap.code.
 repeat match goal with |-context [if ?b then _ else _] => destruct b end;discriminate.
Qed.
Lemma event old:
 ((word old 89888 =? 2) && (TrapLogic.mode old =? 3) && TrapCases.fired (word old 235492) 8=true <-> ecall old).
Proof. unfold ecall. rewrite !andb_true_iff,!Z.eqb_eq. tauto. Qed.
Lemma zero old : PipelineTrapDetail.cause old=0 <-> ecall old.
Proof.
 rewrite <-event. unfold PipelineTrapDetail.cause,PipelineTrapCause.code.
 destruct (_ && _ && _);[tauto|]. split;[exact (fun Q=>False_rect _ (expected old Q))|discriminate].
Qed.
Lemma cause old : ~ecall old -> PipelineTrapDetail.cause old=ModeNextTrap.cause old.
Proof.
 rewrite <-event. intro H. unfold PipelineTrapDetail.cause,PipelineTrapCause.code.
 rewrite (proj1 (not_true_iff_false _) H). reflexivity.
Qed.
Lemma nonzero old st : ~ecall old -> PipelineTrapDetail.cause old=ModeNextCause.exception st ->
 ModeNextCause.exception st<>0.
Proof. intros E C. rewrite <-C,(cause old E). apply expected. Qed.
Definition value old st :=
 let x:=word old 89888 in
 if x =? 2 then True
 else if x =? 16 then PipelineTrapValue.payload old=word st 100104
 else if x =? 32 then PipelineTrapValue.payload old=word st 100095
 else if x =? 64 then True
 else if x =? 128 then PipelineTrapValue.payload old=(if flag st 66481 then PipelineTrapValue.illegal (word st 209152) else 0)
 else FtqPcRead.pc old=0.
Lemma value_iff old st : ~ecall old -> (PipelineTrapDetail.value old st <-> value old st).
Proof.
 intro E. unfold PipelineTrapDetail.value,value. cbv zeta.
 destruct (word old 89888 =? 2);[|reflexivity].
 rewrite zero. tauto.
Qed.
Definition report (env:nat->State) (s:nat->IFF) j :=
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env (S j)) in
 ~PipelineIrqAdmits.missed old /\ ~mdeleg old /\
 PipelineTrapTarget.direct s j /\ EpcStep.even old /\
 ModeNextTrap.cause old=ModeNextCause.exception st /\
 value old st /\ ~KnownMismatch.seip env s j i.
Theorem simplify env s j : ~ecall (fst(s j)) ->
 (PipelineTrapDecision.report env s j <-> report env s j).
Proof.
 intro N. unfold PipelineTrapDecision.report,PipelineTrapDecision.decision,PipelineTrapDetail.conditions,report.
 cbv zeta. rewrite machine. setoid_rewrite (cause _ N). setoid_rewrite (value_iff _ _ N).
 pose proof (expected (fst(s j))) as F.
 split.
 - intros [[M [D _]] [T [P [C X]]]]. exact (conj M (conj D (conj T (conj P (conj C X))))).
 - intros [M [D [T [P [C X]]]]]. exact (conj (conj M (conj D (or_introl (eq_ind _ (fun x=>x<>0) F _ C)))) (conj T (conj P (conj C X)))).
Qed.
End PipelineTrapSimple.
