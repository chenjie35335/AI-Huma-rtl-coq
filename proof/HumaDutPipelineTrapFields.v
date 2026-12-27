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
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapReference HumaDutPipelineTrapTarget
 HumaDutCsrNormalPins HumaDutModeNextRef HumaDutModeNextCause HumaDutTransactions.
Module PipelineTrapFields.
Import PipelineTrapBank PipelineTrapReference CsrNormalPins Transactions.
Local Open Scope Z_scope.
Definition other st m s :=
 let q:=if flag st 66481 then m else s in
 value_of st q=word st (pre (cs q)).
Lemma side d st m s : observed d st -> (LoadDecode.accepted st=true -> CsrCommands.quiet st) -> other st m s.
Proof.
 intros H Q. unfold other,value_of. rewrite (BankRead.off st _ Q). reflexivity.
Qed.
Lemma unpack c: 0<=c<2^4 -> CsrCause.pack false c=c.
Proof.
 intro B. change (0<=c<16) in B.
 assert (D:c=0 \/ c=1 \/ c=2 \/ c=3 \/ c=4 \/ c=5 \/ c=6 \/ c=7 \/ c=8 \/ c=9 \/ c=10 \/ c=11 \/ c=12 \/ c=13 \/ c=14 \/ c=15) by lia.
 repeat destruct D as [D|D];subst c;reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma payload:good d st 32 (join 32 5 (RV.lit 27 0) (node 224223)) (ModeNextCause.exception st).
Proof.
 rewrite <- (ModeNextCause.reference d st H).
 destruct (PhysicalPc.get _ _ H 224223 5 834 178 ltac:(vm_compute;auto)) as [B X].
 pose proof (join_value d st 27 5 (RV.lit 27 0) (node 224223) 0 _ ltac:(lia) ltac:(lia) eq_refl X) as Y.
 unfold parts in Y. rewrite Z.shiftl_0_l,Z.lor_0_l, (Z.mod_small _ _ B) in Y.
 split;[unfold ModeNextRef.cause;lia|exact Y].
Qed.
Lemma value_from a b x : good d st 32 (node a) (word st b) ->
 good d st 32 (node b) x -> word st a=x.
Proof. intros [_ A] [_ B]. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ A).
 unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ B). Qed.
Hypothesis A:PhysicalGuard.active st.
Hypothesis I:flag st 208728=false.
Hypothesis T:flag st 99521=true.
Lemma ref_epc :
 word st 100542 = (if flag st 66481 then value_of st csr39 else EpcRef.base (word st 104617)) /\
 word st 100646 = (if flag st 66481 then EpcRef.base (word st 104617) else value_of st csr47).
Proof.
 destruct (PipelineTrapReference.ref39 d st H A I T) as [X U].
 destruct (PipelineTrapReference.ref47 d st H A I T) as [Y V].
 pose proof (tap_bit d st H 66481 835 245 ltac:(vm_compute;auto)) as D.
 pose proof (EpcRef.align d st H) as C.
 split.
 - exact (value_from 100542 74086 _ X (LoadLogic.mux d st H 74086 835 672 32 66481 (node 74073) EpcRef.aligned _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D U C)).
 - exact (value_from 100646 73280 _ Y (LoadLogic.mux d st H 73280 835 671 32 66481 EpcRef.aligned (node 73267) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D C V)).
Qed.
Lemma ref_cause :
 word st 100543 = (if flag st 66481 then value_of st csr40 else ModeNextCause.exception st) /\
 word st 100656 = (if flag st 66481 then ModeNextCause.exception st else value_of st csr45).
Proof.
 destruct (PipelineTrapReference.ref40 d st H A I T) as [X U].
 destruct (PipelineTrapReference.ref45 d st H A I T) as [Y V].
 pose proof (tap_bit d st H 66481 835 245 ltac:(vm_compute;auto)) as D.
 split.
 - exact (value_from 100543 82181 _ X (LoadLogic.mux d st H 82181 835 679 32 66481 (node 82155) (join 32 5 (RV.lit 27 0) (node 224223)) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D U payload)).
 - exact (value_from 100656 89405 _ Y (LoadLogic.mux d st H 89405 835 681 32 66481 (join 32 5 (RV.lit 27 0) (node 224223)) (node 89392) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D payload V)).
Qed.
Lemma ref_tval :
 word st 100551 = (if flag st 66481 then value_of st csr41 else word st 83903) /\
 word st 100661 = (if flag st 66481 then word st 83903 else value_of st csr48).
Proof.
 destruct (PipelineTrapReference.ref41 d st H A I T) as [X U].
 destruct (PipelineTrapReference.ref48 d st H A I T) as [Y V].
 pose proof (tap_bit d st H 66481 835 245 ltac:(vm_compute;auto)) as D.
 pose proof (PhysicalPc.get _ _ H 83903 32 838 155 ltac:(vm_compute;auto)) as C.
 split.
 - exact (value_from 100551 83916 _ X (LoadLogic.mux d st H 83916 838 325 32 66481 (node 83417) (node 83903) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D U C)).
 - exact (value_from 100661 89868 _ Y (LoadLogic.mux d st H 89868 838 326 32 66481 (node 83903) (node 89865) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D C V)).
Qed.
End Circuit.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Let A:PhysicalGuard.active st:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Hypothesis I:CsrIrq.taken old=false.
Hypothesis S0:CsrIrq.synchronous old=true.
Hypothesis N:TrapAgreement.mismatch old=false.
Hypothesis C:CsrIrq.arbitration old st.
Hypothesis M:ModeNextTrap.aligned old st.
Let K:LdEnable.trap old=true.
Proof. unfold LdEnable.trap. now rewrite I,S0. Qed.
Let R:flag old 57020=negb (flag st 66481).
Proof.
 pose proof (proj2 (ModeNextTrap.exact _ _ _ _ i L I S0 N) M) as Y.
 fold old st in Y. unfold ModePolicy.route in Y. now rewrite I,S0 in Y.
Qed.
Let T: flag st 99521=true.
Proof. now rewrite <- (proj2 C I). Qed.
Lemma irq d : observed d st -> flag st 208728=false.
Proof. intro H. now rewrite (Interrupt.selected d st H A),<-(proj1 C). Qed.
Lemma reported n c : (27<=n<=61)%nat -> wiring n c ->
 (passes st n <-> word st (post c) = word st (spec c)).
Proof.
 intros B W.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound X].
 pose proof (ModeEvent.last _ _ _ _ i L Bound (ModeEvent.flush p old P K)) as Y.
 fold st in Y.
 rewrite (CsrPrecise.exact_value d st H n c i A B W Bound (X _ (proj1 W))).
 unfold sampled. rewrite Y. reflexivity.
Qed.
Lemma epc:
 (passes st 39 /\ passes st 47 <-> TrapNextEpc.aligned st /\ other st csr39 csr47).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (ref_epc d st H A (irq d H) T) as [X Y].
 rewrite (reported 39 bank39 ltac:(lia) pin39), (reported 47 bank47 ltac:(lia) pin47).
 cbn [post spec bank39 bank47].
 rewrite (dut39 p old P I S0 N st U),(dut47 p old P I S0 N st U),R,X,Y.
 pose proof (proj2 (EpcTrace.report _ _ _ _ L A K)) as PC. fold old st in PC.
 assert (G:word old 130106 = EpcRef.base (word st 104617) <-> TrapNextEpc.aligned st).
 { rewrite <- PC. unfold TrapNextEpc.aligned. rewrite <- TrapNextEpc.parity, <- EpcRef.exact. split;apply eq_sym. }
 unfold other. destruct (flag st 66481);cbn [negb cs pre bank39 bank47 csr39 csr47];intuition congruence.
Qed.
Lemma cause:
 (passes st 40 /\ passes st 45 <-> IrqVector.code old=ModeNextCause.exception st /\ other st csr40 csr45).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (ref_cause d st H A (irq d H) T) as [X Y].
 rewrite (reported 40 bank40 ltac:(lia) pin40), (reported 45 bank45 ltac:(lia) pin45).
 cbn [post spec bank40 bank45].
 pose proof (proj2 (IrqWindow.event _ _ _ _ i L E)) as W.
 unfold IrqWinner.open_window in W. fold old in W.
 pose proof I as J. unfold CsrIrq.taken in J. rewrite W in J. cbn [andb] in J.
 apply orb_false_iff in J as [Lo Hi].
  pose proof (TrapLogic.twins p old P 56995 104 632 57007 104 633 56992 56984 56975 94 727 94 726 94 725
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as B.
  pose proof (TrapLogic.twins p old P 56996 108 87 57008 108 88 56994 56986 56977 104 631 104 630 104 629
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as D.
 unfold IrqVector.code,other.
 rewrite (dut40 p old P I S0 N st U),(dut45 p old P I S0 N st U),R,X,Y.
 rewrite (ReadRoute.bit_value _ _ _ _ B),(ReadRoute.bit_value _ _ _ _ D),Lo,Hi.
 rewrite (unpack _ (proj1 (PhysicalPc.get p old P 57075 4 357 310 ltac:(vm_compute;auto)))),
   (unpack _ (proj1 (PhysicalPc.get p old P 57096 4 356 167 ltac:(vm_compute;auto)))).
 destruct (flag st 66481);cbn [negb cs pre bank40 bank45 csr40 csr45];intuition congruence.
Qed.
Lemma tval :
 (passes st 41 /\ passes st 48 <-> word old 57119=word st 83903 /\ other st csr41 csr48).
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
 destruct (ref_tval d st H A (irq d H) T) as [X Y].
 rewrite (reported 41 bank41 ltac:(lia) pin41), (reported 48 bank48 ltac:(lia) pin48).
 cbn [post spec bank41 bank48].
 rewrite (dut41 p old P I S0 N st U),(dut48 p old P I S0 N st U),R,X,Y.
 unfold other. destruct (flag st 66481);cbn [negb cs pre bank41 bank48 csr41 csr48];intuition congruence.
Qed.
End Step.
End PipelineTrapFields.
