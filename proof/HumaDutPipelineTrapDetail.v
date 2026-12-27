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
From Huma Require Import HumaDutPipelineTrapCheck HumaDutPipelineTrapCause HumaDutPipelineTrapValue HumaDutKnownMismatch
 HumaDutEpcStep HumaDutEpcTrace HumaDutFtqPcRead.
Module PipelineTrapDetail.
Local Open Scope Z_scope.
Import PipelineTrapValue.
Definition cause old := PipelineTrapCause.code (word old 89888) (TrapLogic.mode old) (word old 235492).
Definition value old st :=
 let x:=word old 89888 in
 if x =? 2 then (cause old=0 -> word st 83457=0)
 else if x =? 16 then payload old=word st 100104
 else if x =? 32 then payload old=word st 100095
 else if x =? 64 then True
 else if x =? 128 then payload old=(if flag st 66481 then illegal (word st 209152) else 0)
 else FtqPcRead.pc old=0.
Definition conditions (env:nat->State) (s:nat->IFF) j i :=
 let old:=fst(s j) in let st:=fst(s(S j)) in
 EpcStep.even old /\ cause old=ModeNextCause.exception st /\ value old st /\ ~KnownMismatch.seip env s j i.
Lemma classify old st:
 In (word old 89888) [2;16;32;64;128;2048] ->
 word st 104617=word old 130106 -> word old 130106=FtqPcRead.pc old ->
 (hardware old=value_at st (cause old) <-> value old st).
Proof.
 intros K P R. unfold hardware,value,value_at,cause,PipelineTrapCause.code,ModeNextTrap.code.
 destruct K as [K|[K|[K|[K|[K|[K|[]]]]]]];rewrite <- K.
 - destruct (TrapLogic.mode old =? 3), (TrapCases.fired (word old 235492) 8),
     (TrapLogic.mode old =? 0), (TrapLogic.mode old =? 1);
    cbn [Z.eqb Pos.eqb andb orb]; intuition congruence.
 - reflexivity.
 - reflexivity.
 - cbn [Z.eqb Pos.eqb orb andb]. intuition congruence.
 - reflexivity.
 - cbn [Z.eqb Pos.eqb orb andb]. intuition congruence.
Qed.
Theorem fields start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot(env(S j)) in
 Priority.event (env j) (env(S j)) old i -> CsrIrq.taken old=false -> CsrIrq.synchronous old=true ->
 PipelineTrapCheck.control env s j ->
 (PipelineTrapCheck.fields env s j i <-> conditions env s j i).
Proof.
 intros L old st i E I T Z.
 destruct (PipelineTrapCheck.classified _ _ _ _ L E I T Z) as [N [C _]]. fold old st in N,C.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p P].
 destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 assert (K:LdEnable.trap old=true) by (unfold LdEnable.trap;now rewrite I,T).
 pose proof (proj2 (EpcTrace.report _ _ _ _ L A K)) as PC.
 pose proof (proj1 (EpcTrace.paired _ _ _ _ (DutEdge.previous _ _ _ _ L))) as V.
 pose proof (TrapNextEpc.pc _ _ _ _ L A K) as B.
 fold old st in PC,V,B.
 assert (X:flag st 208728=false) by (now rewrite (Interrupt.selected d st D A),<- (proj1 C)).
 pose proof (PipelineTrapCause.result p old P (proj2 (IrqWindow.event _ _ _ _ i L E)) I T N) as Y.
 fold (cause old) in Y.
 unfold PipelineTrapCheck.fields,conditions. fold st old.
 rewrite <- B,Y,(actual p old P I T N),(PipelineTrapValue.reference d st D A X),(KnownMismatch.seip_iff env s j i).
 pose proof (classify old st (proj1 (ModeNextTrap.possible p old P I T N)) PC V) as H.
 split;intros (J&Q&U&R);refine (conj J (conj Q (conj _ R))).
 - apply (proj1 H). now rewrite Q.
 - rewrite <-Q. exact (proj2 H U).
Qed.
End PipelineTrapDetail.
