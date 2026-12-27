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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutIrqSources HumaDutIrqWinner HumaDutIrqExact
 HumaDutIrqAllow HumaDutPriority HumaDutIrqVector HumaDutModeRef HumaDutIrqCoverage
 HumaDutEpcStep HumaDutSeip HumaDutVector HumaDutChecker HumaDutReadTrace.
From Huma Require Import HumaDutTrapNextAdmits.
From Huma Require Import HumaDutTrapNextVector HumaDutIrqMasks HumaDutIrqBits HumaDutIrqHold
  HumaDutModeEvent HumaDutCsrCause.
From Huma Require Import HumaDutTrapNextSeip HumaDutFtqPcRead HumaDutEpcTrace
  HumaDutIrqEpc HumaDutEpcRef HumaDutIrqTarget.
From Huma Require Import HumaDutTrapNextEpc HumaDutCauseRef HumaDutCauseStep.
From Huma Require Import HumaDutPipelineIrqReport HumaDutRedirect HumaDutTvec HumaDutNpcEvent HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutRedirectStep.
Import Capture.
From Huma Require Import HumaDutPipelineTrapEvent HumaDutPipelineIrqTarget HumaDutModeNextTrap HumaDutModeNextPort
  HumaDutModePolicy HumaDutIrqWindow.
Module PipelineTrapTarget.
Local Open Scope Z_scope.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma fixed k p n a b pa na pb nb g pg ng t pt nt :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) (node t) (node a))) ->
  row_at cells pg ng = Some (eqn g (VExprBinOp VBinLAnd (tap_expr 1 (Tap a 32 (Some 0) pa na)) (node b))) ->
  located pa na a 32 -> located pb nb b 1 -> located pt nt t 32 ->
  flag st b = false -> word st k = word st a.
Proof.
  intros R Q A B T M.
  assert (P : proper 1 (Tap a 32 (Some 0) pa na)).
  { unfold proper. cbn [key size offset page index]. repeat split;try assumption;try lia. }
  pose proof (RobFlags.bit_at _ _ H _ P) as X.
  change (pick st 1 (Tap a 32 (Some 0) pa na)) with (bitSlice (word st a) 0 1) in X.
  pose proof (tap_bit _ _ H _ _ _ B) as Y.
  assert (G : PhysicalGuard.read d st g false).
  { apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in Y. rewrite X. unfold node. cbn [evalExpr]. rewrite Y.
    rewrite M. destruct (bitSlice (word st a) 0 1 =? 1);reflexivity. }
  pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) G
    (PhysicalPc.get _ _ H _ _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ A))) as U.
  unfold word at 1. now rewrite (WbBase.observed_pin _ _ _ _ _ U).
Qed.
Lemma raw : IrqWinner.open_window st -> CsrIrq.taken st=false -> Redirect.vector st=Vector.tv st.
Proof.
  intros W T. unfold CsrIrq.taken in T. unfold IrqWinner.open_window in W. rewrite W in T.
  cbn [andb] in T. apply orb_false_iff in T as [A B].
  pose proof (TrapLogic.twins d st H 56995 104 632 57007 104 633 56992 56984 56975 94 727 94 726 94 725
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as M.
  pose proof (TrapLogic.twins d st H 56996 108 87 57008 108 88 56994 56986 56977 104 631 104 630 104 629
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as S.
  unfold Redirect.vector,Vector.tv. destruct (flag st 57020).
  - apply (fixed 57108 359 97 235475 57007 848 834 104 633 57107 108 89 57106 358 139);
      [vm_compute;auto..|now rewrite (ReadRoute.bit_value _ _ _ _ M)].
  - apply (fixed 57112 358 137 235477 57008 848 836 108 88 57111 114 776 57110 357 308);
      [vm_compute;auto..|now rewrite (ReadRoute.bit_value _ _ _ _ S)].
Qed.
End Circuit.
Import TrapNextVector.
Definition direct (s:nat->IFF) j := last_value s j (flag (fst(s j)) 57020) mod 4=0.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Let A:PhysicalGuard.active st:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma history : Vector.direct old <-> direct s j.
Proof.
 unfold direct,Vector.direct. fold old.
 assert (V:Vector.tv old=current old (flag old 57020)).
 { unfold Vector.tv,current. destruct (flag old 57020);reflexivity. }
 rewrite V. pose proof (TrapNextAdmits.past _ _ _ _ _ L E) as N.
 unfold old. destruct j as [|k];[contradiction|].
 rewrite (reconstruct_vector _ _ _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis S0:CsrIrq.synchronous old=true.
Lemma npc: CsrIrq.arbitration old st -> TrapAgreement.mismatch old=false -> ModeNextTrap.aligned old st ->
 (passes st 24 <-> direct s j).
Proof.
 intros C N M. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p P].
 pose proof (proj2 (ModeNextTrap.exact _ _ _ _ i L I S0 N) M) as R. fold old st in R.
 unfold ModePolicy.route in R. rewrite I,S0 in R.
 pose proof (proj1 (Vector.shared _ _ _ _ L) R) as V. fold st old in V.
 assert (K:LdEnable.trap old=true) by (unfold LdEnable.trap;rewrite I,S0;reflexivity).
 assert (Y:word st 99521=1) by (apply Z.eqb_eq;change (flag st 99521=true);now rewrite <- (proj2 C I)).
 assert (X:word st 208728 = 0).
 { apply Z.eqb_eq. apply negb_false_iff.
   rewrite (RedirectStep.nonzero _ (proj1 (PhysicalPc.get d st H 208728 1 160 14 ltac:(vm_compute;auto)))).
   change (flag st 208728=false).
   rewrite (Interrupt.selected d st H A),<-(proj1 C). exact I. }
 assert (F:word st 99521 <> 0) by lia.
 pose proof (PipelineIrqTarget.dispatch _ _ _ _ L E C N (or_intror F) K) as D. fold old st i in D. rewrite D,
   (raw p old P (proj2 (IrqWindow.event _ _ _ _ i L E)) I), <-history.
 unfold PhysicalPc.result,PhysicalPc.branch,Vector.direct. rewrite X,Y,V.
 change (Vector.tv old=Vector.tv old/4*4 <-> Vector.tv old mod 4=0).
 pose proof (Z.div_mod (Vector.tv old) 4 ltac:(lia)). lia.
Qed.
Definition controls:=passes st 24 /\ passes st 25 /\ passes st 26 /\ passes st 27.
Theorem exact :
 (DutTrace.guarded old (nth 113 assert_ports (0,0)) /\ controls <->
 TrapNextReplay.failure s j=false /\ (IrqAllow.gs old=true \/ TrapNextAdmits.routing s j) /\
 flag st 99521=true /\ ModeNextTrap.aligned old st /\ direct s j).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (TrapNextReplay.diagnostic _ _ _ _ P) as R.
 pose proof (TrapAgreement.on_trace _ _ _ _ P) as D. fold old in D,R.
 pose proof (proj1 (proj2 E)) as U.
 pose proof (PipelineTrapEvent.arbitration _ _ _ _ L E) as B.
 pose proof (PipelineTrapEvent.synchronous _ _ _ _ L E I) as W.
 fold old st in B,W. rewrite S0 in W. unfold controls. split.
 - intros [G [X [Y [Z M]]]]. pose proof (proj1 B (conj Y Z)) as C.
   pose proof (proj1 D G U) as N.
   pose proof (proj1 (ModeNextPort.synchronous _ _ _ _ L A C I S0 N) M) as H.
   destruct (proj1 W (conj Y Z)) as [Q T].
   exact (conj (proj1 R G U) (conj Q (conj (eq_sym T) (conj H (proj1 (npc C N H) X))))).
 - intros (F&Q&T&H&V). pose proof (proj2 R (fun _=>F)) as G.
   pose proof (proj1 D G U) as N. pose proof (proj2 W (conj Q (eq_sym T))) as [Y Z].
   pose proof (proj1 B (conj Y Z)) as C.
   exact (conj G (conj (proj2 (npc C N H) V) (conj Y (conj Z (proj2 (ModeNextPort.synchronous _ _ _ _ L A C I S0 N) H))))).
Qed.
End Step.
End PipelineTrapTarget.
