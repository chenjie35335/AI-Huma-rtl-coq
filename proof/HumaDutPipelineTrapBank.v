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
Module PipelineTrapBank.
Local Open Scope Z_scope.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis I:CsrIrq.taken st=false.
Hypothesis E:CsrIrq.synchronous st=true.
Hypothesis N:TrapAgreement.mismatch st=false.
Lemma grant : BankRead.grant st=false.
Proof.
 unfold BankRead.grant. destruct (ModeNextTrap.possible d st H I E N) as [X _].
 destruct X as [X|[X|[X|[X|[X|[X|[]]]]]]];rewrite <-X;reflexivity.
Qed.
Lemma supervisor:PhysicalGuard.read d st 57099 (negb (flag st 57020)).
Proof.
 pose proof (proj1 (ModeDut.controls d st H)) as V.
 pose proof (TrapAgreement.agreement d st H) as A. rewrite N in A.
 change (Bool.eqb (flag st 57100) (flag st 89897) = true) in A.
 apply (proj1 (Bool.eqb_true_iff _ _)) in A.
 pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 57100 346 62 57020 57029 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto))
      (tap_bit _ _ H 57029 339 166 ltac:(vm_compute;auto)))) as C.
 rewrite C,(ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d st H))),I,E in A.
 destruct (flag st 57020),(flag st 57029);try exact V;discriminate A.
Qed.
Variables next:State.
Hypothesis U:DutEdge.updates d st next.
Lemma update q nq read nr post np k pk nk gate b x y w nw mux_id pm nm hit nh a test_id nt :
 located 848 nq q 32 ->
 row_at cells 846 nr = Some (EdgeRetire.register read 32 q) ->
 row_at cells 846 np = Some (EdgeRetire.register post 32 mux_id) ->
 row_at cells pk nk = Some (assignment k 32 (VExprCond (node gate) x (node q))) ->
 row_at cells 8 nh = Some (eqn hit (test (node 235494) (RV.lit 12 a))) -> 0<=a<2^12 ->
 row_at cells 306 nt = Some (eqn test_id (VExprBinOp VBinBAnd (node 57254) (node hit))) ->
 located 322 nw w 32 ->
 row_at cells pm nm = Some (assignment mux_id 32 (VExprCond (node test_id) (node w) (node k))) ->
 PhysicalGuard.read d st gate b -> good d st 32 x y ->
 word next post = (if b then y else word next read).
Proof.
 intros Q R P K X B F W M G A.
 pose proof (PhysicalPc.get _ _ H _ _ _ _ Q) as V.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) G A V) as L.
 pose proof (CsrReadonly.select _ _ H _ _ _ X B) as Y.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ F (tap_bit _ _ H 57254 302 524 ltac:(vm_compute;auto)) Y) as Z0.
 rewrite (BankRead.grant_value d st H),grant in Z0.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) Z0 (PhysicalPc.get _ _ H _ _ _ _ W) L) as T.
 rewrite (CsrReadonly.sample _ _ H _ _ _ _ _ _ _ _ _ U R Q ltac:(lia) V).
 exact (CsrReadonly.sample _ _ H _ _ _ _ _ _ pm nm _ U P ltac:(unfold located;rewrite M;split;reflexivity) ltac:(lia) T).
Qed.
Lemma dut39 : word next 232783 = (if flag st 57020 then word st 130106 else word next 232770).
Proof.
 exact (update 235484 843 232770 804 232783 817 323793 346 68 57020 _ (node 130106) _
   57322 711 323792 348 243 57267 936 833 57268 233
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H 130106 32 267 631 ltac:(vm_compute;auto))).
Qed.
Lemma dut47 : word next 232796 = (if negb (flag st 57020) then word st 130106 else word next 232802).
Proof.
 exact (update 235476 835 232802 836 232796 830 323577 352 197 57099 _ (node 130106) _
   57403 717 323576 355 272 57286 945 321 57287 242
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) supervisor (PhysicalPc.get _ _ H 130106 32 267 631 ltac:(vm_compute;auto))).
Qed.
Lemma dut40 : word next 232781 = (if flag st 57020 then CsrCause.pack (flag st 57007) (word st 57075) else word next 232768).
Proof.
 exact (update 235485 844 232768 802 232781 815 323785 358 140 57020 _ (CsrCause.payload 57007 57075) _
   57329 712 323784 359 98 57269 937 834 57271 234
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (CsrCause.payload_good d st H 57007 57075 104 633 357 310 ltac:(vm_compute;auto) ltac:(vm_compute;auto))).
Qed.
Lemma dut45 : word next 232795 = (if negb (flag st 57020) then CsrCause.pack (flag st 57008) (word st 57096) else word next 232801).
Proof.
 exact (update 235478 837 232801 835 232795 829 323565 357 309 57099 _ (CsrCause.payload 57008 57096) _
   57417 719 323564 358 138 57290 947 322 57292 244
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) supervisor (CsrCause.payload_good d st H 57008 57096 108 88 356 167 ltac:(vm_compute;auto) ltac:(vm_compute;auto))).
Qed.
Lemma dut41 : word next 232792 = (if flag st 57020 then word st 57119 else word next 232779).
Proof.
 exact (update 235488 847 232779 813 232792 826 323656 346 67 57020 _ (node 57119) _
   57364 713 323655 348 242 57276 940 835 57277 237
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H 57119 32 322 709 ltac:(vm_compute;auto))).
Qed.
Lemma dut48 : word next 232798 = (if negb (flag st 57020) then word st 57119 else word next 232804).
Proof.
 exact (update 235480 839 232804 838 232798 832 323464 352 196 57099 _ (node 57119) _
   57432 721 323463 355 271 57295 949 323 57296 246
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) supervisor (PhysicalPc.get _ _ H 57119 32 322 709 ltac:(vm_compute;auto))).
Qed.
End Circuit.
End PipelineTrapBank.
