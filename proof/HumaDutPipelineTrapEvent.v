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
Module PipelineTrapEvent.
Local Open Scope Z_scope.
Lemma compare_port d st (H:observed d st) j p n r a b g v x y :
 PhysicalGuard.active st ->
 nth_error checker_ports j=Some [(g,v)] ->
 row_at cells p n=Some (eqn r (test (node a) (node b))) ->
 row_at outputs 0 (2*j)=Some (eqn g (node 334309)) ->
 row_at outputs 0 (2*j+1)=Some (eqn v (node r)) ->
 rd d st a=value 1 (Z.b2z x) -> rd d st b=value 1 (Z.b2z y) ->
 (passes st j <-> x=y).
Proof.
 intros A N R G D X Y.
 pose proof (CsrPrecise.comparator d st H p n r a b _ _ 1 R X Y
    ltac:(destruct x;cbn;lia) ltac:(destruct y;cbn;lia)) as B.
 pose proof (CsrAlias.driven H 115 28 334309 _ _ ltac:(vm_compute;auto) G) as U.
 pose proof (CsrAlias.driven H p n r _ _ ltac:(unfold located;rewrite R;split;reflexivity) D) as V.
 assert (En:DutTrace.signal st g 1 1).
 { destruct (CsrExact.report _ _ H A) as [P W]. split;[exact P|now rewrite U]. }
 unfold passes. rewrite (nth_error_nth _ _ [] N),Forall_cons_iff. split.
 - intros [L _]. destruct (L En) as [_ Z]. cbn [snd] in Z. rewrite V,B in Z.
   destruct x,y;reflexivity || discriminate.
 - intros ->. split;[|constructor]. intros _. split;[change (0<=1<2);lia|].
   cbn [snd]. now rewrite V,B,Z.eqb_refl.
Qed.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Let A:PhysicalGuard.active st:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma pair:
 (passes st 25 <-> CsrIrq.taken old || CsrIrq.synchronous old = raised (CsrIrq.cause st) || flag st 99521) /\
 (passes st 26 <-> CsrIrq.taken old=raised (CsrIrq.cause st)).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 assert (F:Bank.Frame d st) by (destruct H;constructor;assumption).
 destruct (CsrIrq.history p old P st U) as [X Y].
 destruct (PhysicalEvent.irq F _ _ (CsrIrq.code d st H)
    (PhysicalGuard.field _ _ _ _ (tap_bit d st H 99521 831 429 ltac:(vm_compute;auto))) A) as [M N].
 split.
 - exact (compare_port d st H 25 832 477 103231 232765 100663 362396 362397 _ _ A
   eq_refl ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
   (source_read F 846 799 _ _ _ ltac:(vm_compute;auto) X) M).
 - exact (compare_port d st H 26 833 200 103254 232766 103245 362398 362399 _ _ A
   eq_refl ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
   (source_read F 846 800 _ _ _ ltac:(vm_compute;auto) Y) N).
Qed.
Theorem arbitration : passes st 25 /\ passes st 26 <-> CsrIrq.arbitration old st.
Proof.
 rewrite (proj1 pair),(proj2 pair). unfold CsrIrq.arbitration.
 destruct (CsrIrq.taken old),(raised (CsrIrq.cause st));cbn [orb];intuition discriminate.
Qed.
Theorem interrupt : passes st 26 <-> IrqAllow.gs old=true \/ TrapNextAdmits.routing s j.
Proof. rewrite (proj2 pair). exact (TrapNextAdmits.presence_iff _ _ _ _ i L E). Qed.
Theorem synchronous: CsrIrq.taken old=false ->
 (passes st 25 /\ passes st 26 <->
 (IrqAllow.gs old=true \/ TrapNextAdmits.routing s j) /\ CsrIrq.synchronous old=flag st 99521).
Proof.
 intro T. rewrite <-interrupt,arbitration,(proj2 pair). unfold CsrIrq.arbitration. rewrite T. tauto.
Qed.
End Step.
End PipelineTrapEvent.
