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
From Huma Require Import HumaDutPipelineTrapDetail HumaDutReadTree HumaDutLoadAddress HumaDutStoreDecode.
Module PipelineTrapAddress.
Import LoadAddress LoadDecode.
Local Open Scope Z_scope.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Act:PhysicalGuard.active st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma fault :
 (flag st 213766=true -> memory st=true /\ writing st=true /\ LoadDecode.fault st=true) /\
 (flag st 213686=true -> memory st=true /\ writing st=false /\ LoadDecode.fault st=true).
Proof.
 destruct (LoadDecode.decode_paths _ _ H Act) as [X209290 [X213086 _]].
 set (w:=writing st).
  assert (X104581 : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 Act)).
  assert (X213621 : B 213621 (negb w)).
  { apply (compute _ _ H 213621 1 251 339
      (VExprCond (node 213086) (RV.lit 1 0) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X213086.
    rewrite X213086. unfold w;destruct (writing st);reflexivity. }
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as X208728.
  pose proof (tap_bit _ _ H 212721 828 249 ltac:(vm_compute;auto)) as X212721.
  pose proof (tap_bit _ _ H 213711 828 675 ltac:(vm_compute;auto)) as X213711.
  assert (Z0 : good d st 1 (RV.lit 1 0) (Z.b2z false)) by (split; [cbn;lia|reflexivity]).
  pose proof (gate_neg _ _ H 213849 828 353 212721 _ ltac:(vm_compute;reflexivity) X212721) as X213849.
  pose proof (gate_and _ _ H 213636 828 785 213711 213621 _ _ ltac:(vm_compute;reflexivity) X213711 X213621) as X213636.
  pose proof (gate_and _ _ H 213716 828 786 213711 213086 _ _ ltac:(vm_compute;reflexivity) X213711 X213086) as X213716.
  pose proof (ReadTree.select_bit _ _ H 213650 828 896 212721 (node 213636) (RV.lit 1 0) _ _ false ltac:(vm_compute;reflexivity) X212721 (ReadTree.good_bit _ _ _ _ X213636) Z0) as X213650.
  pose proof (ReadTree.select_bit _ _ H 213730 828 897 212721 (node 213716) (RV.lit 1 0) _ _ false ltac:(vm_compute;reflexivity) X212721 (ReadTree.good_bit _ _ _ _ X213716) Z0) as X213730.
  pose proof (gate_and _ _ H 213746 829 306 209290 213730 _ _ ltac:(vm_compute;reflexivity) X209290 X213730) as X213746.
  pose proof (gate_and _ _ H 213756 829 880 104581 213746 _ _ ltac:(vm_compute;reflexivity) X104581 X213746) as X213756.
  pose proof (gate_drop _ _ H 213766 830 389 208728 213756 _ _ ltac:(vm_compute;reflexivity) X208728 X213756) as X213766.
  pose proof (gate_and _ _ H 213665 829 305 209290 213650 _ _ ltac:(vm_compute;reflexivity) X209290 X213650) as X213665.
  pose proof (gate_and _ _ H 213675 829 879 104581 213665 _ _ ltac:(vm_compute;reflexivity) X104581 X213665) as X213675.
  pose proof (gate_drop _ _ H 213686 830 388 208728 213675 _ _ ltac:(vm_compute;reflexivity) X208728 X213675) as X213686.
 rewrite (ReadRoute.bit_value _ _ _ _ X213766), (ReadRoute.bit_value _ _ _ _ X213686).
 unfold LoadDecode.fault, w. destruct (flag st 208728), (memory st), (flag st 212721), (flag st 213711), (writing st);cbn [negb andb orb];try rewrite orb_true_r;intuition congruence.
Qed.
Lemma load:
 flag st 213686=true -> word st 100095=va st.
Proof.
 intro L. destruct (proj2 fault L) as [X0 [N Q]].
 destruct (LoadDecode.decode_paths d st H Act) as (M&W&F&_).
 assert (I:flag st 208728=false).
 { unfold memory,accepted in X0. rewrite !andb_true_iff in X0. apply negb_true_iff. tauto. }
 unfold failed in F. rewrite X0,Q in F. rewrite X0 in M. rewrite N in W.
 destruct Act as [Active _].
  assert (R : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) Active).
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as Y. rewrite I in Y.
  assert (Z0 : good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (X : good d st 32 (node 212615) (va st)) by
    exact (good_tap _ _ H 32 (Tap 212615 32 None 827%nat 875%nat)
      ltac:(lia) ltac:(vm_compute;auto)).
  pose proof (mux _ _ H 83643 830 387 32 7237 (node 212615) (node 83630) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) F X (mapped d st H)) as J.
  pose proof (mux _ _ H 83656 830 867 32 213086 (RV.lit 32 0) (node 83643) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) W Z0 J) as K.
  pose proof (mux _ _ H 83669 831 148 32 209290 (node 83656) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) M K Z0) as U.
  pose proof (mux _ _ H 83682 831 424 32 104581 (node 83669) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R U Z0) as V.
 pose proof (proj2 (LoadLogic.mux _ _ H 100095 832 204 32 208728 (RV.lit 32 0) (node 83682) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y Z0 V)) as T.
 unfold word at 1. now rewrite (WbBase.observed_pin _ _ _ _ _ T).
Qed.
Lemma store:
 flag st 213766=true -> word st 100104=va st.
Proof.
 intro S0. destruct (proj1 fault S0) as [_ [W F]].
 pose proof (proj1 (proj2 (StoreDecode.physical d st H Act))) as P.
 rewrite (TrapNextEpc.signal_word _ _ _ _ P). unfold StoreDecode.address_out. now rewrite W,F.
Qed.
Lemma data:
 (ModeNextCause.exception st=15 -> word st 100104=va st) /\
 (ModeNextCause.exception st=13 -> word st 100095=va st).
Proof.
 unfold ModeNextCause.exception.
 repeat match goal with |- context [if flag st ?k then _ else _] =>
   destruct (flag st k) eqn:?;try solve [split;intros;discriminate]
 end.
 all:split;intro;try discriminate;first [apply store;assumption|apply load;assumption].
Qed.
End Circuit.
Theorem page d old st:observed d st -> PhysicalGuard.active st ->
 PipelineTrapDetail.cause old=ModeNextCause.exception st ->
 (word old 89888=16 \/ word old 89888=32) ->
 (PipelineTrapDetail.value old st <-> PipelineTrapValue.payload old=LoadAddress.va st).
Proof.
 intros H A C W. unfold PipelineTrapDetail.value.
 unfold PipelineTrapDetail.cause,PipelineTrapCause.code,ModeNextTrap.code in C.
 destruct W as [W|W];rewrite W in C |- *.
 - change (15=ModeNextCause.exception st) in C. rewrite (proj1 (data _ _ H A) (eq_sym C)). reflexivity.
 - change (13=ModeNextCause.exception st) in C. rewrite (proj2 (data _ _ H A) (eq_sym C)). reflexivity.
Qed.
End PipelineTrapAddress.
