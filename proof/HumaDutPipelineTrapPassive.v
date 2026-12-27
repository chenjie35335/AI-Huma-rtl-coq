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
From Huma Require Import HumaDutPipelineTrapCheck HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathRequest
 HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutLdFault HumaDutFaultGate HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutCsrNormalMasks HumaDutCsrNormalInject
 HumaDutPipelineSeipDelta HumaDutCsrPathOrdinary HumaDutTrapNextSeip.
Module PipelineTrapPassive.
Import PipelineTrapCheck.
Lemma writes_clear d st : observed d st -> PhysicalGuard.active st ->
 LoadDecode.accepted st=true -> BankRef.asserted st=true -> word st 99521=0.
Proof.
 intros H A F W.
 pose proof (CsrNormalImmediate.writes _ W) as C.
 rewrite LoadHistory.canonical in C.
 pose proof (proj1 (CsrNormalImmediate.instruction _ C)) as Op.
 unfold LoadHistory.opcode in Op. rewrite bitSlice_alt in Op by lia. unfold bitSlice' in Op.
 rewrite Z.div_1_r in Op. change (word st 209152 mod 128=115) in Op.
 destruct (PipelineCsrEcall.clear _ _ H C) as (Y0&Y1&Y2&Y3&G).
 assert (V:flag st 224016=false).
 { rewrite (PipelineZicsrGate.gate _ _ H A F C G).
   rewrite (CsrPathPermit.asserted _ _ H A F C) in W.
   apply andb_prop in W as [P U]. unfold CsrPathRequest.write. rewrite U,andb_true_r.
   exact (proj1 (negb_true_iff _) (proj2 (andb_prop _ _ P))). }
 destruct (LdFault.fetch d st H F) as [P Q].
 destruct (FenceFaultMemory.clear d st H ltac:(lia)) as (J&R&U&W0).
 exact (FaultVector.clear d st H J R (FaultGate.zero _ _ _ P) Y0 Y1 Y2 U W0 Y3
      (PipelineZicsrLegal.clear _ _ H C V) (FaultGate.zero _ _ _ Q)
      (FenceFaultBranch.clear d st H ltac:(lia))).
Qed.
Lemma disabled d st: observed d st -> PhysicalGuard.active st -> flag st 99521=true ->
 LoadDecode.accepted st=true -> CsrCommands.quiet st.
Proof.
 intros H A T F. destruct (BankRef.asserted st) eqn:W.
 - unfold flag in T. rewrite (writes_clear _ _ H A F W) in T. discriminate T.
 - unfold BankRef.asserted in W. repeat rewrite orb_false_iff in W.
   unfold CsrCommands.quiet. tauto.
Qed.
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
Let K:LdEnable.trap old=true.
Proof. unfold LdEnable.trap. now rewrite I,S0. Qed.
Let classified:=PipelineTrapCheck.classified _ _ _ _ L E I S0.
Lemma quiet:control env s j -> (LoadDecode.accepted st=true -> CsrCommands.quiet st).
Proof.
 intros (_&_&T&_). destruct (Frame.at_edge _ _ _ _ L) as [d H]. exact (disabled _ _ H A T).
Qed.
Lemma stopped:control env s j -> flag old 57254=false.
Proof.
 intro Z. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (BankRead.grant_value d old H),(PipelineTrapBank.grant d old H I S0 (proj1 (classified Z))). reflexivity.
Qed.
Section RegisterBank.
Hypothesis Z:control env s j.
Lemma held j0:BankRead.checked j0 -> passes st j0.
Proof.
 intro J. pose proof (quiet Z) as Q.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [H V]].
 assert (Z0:terminal st i=true -> flag old 57254=false) by (intro;exact (stopped Z)).
 assert (R:(28<=j0<=61)%nat) by (unfold BankRead.checked in J;lia).
  assert (B : passes st 28 /\ passes st 32).
  { apply (proj2 (CsrPrecise.readonly _ _ _ _ L A)). intro T.
    apply (proj1 (same_write p old H)). exact (CsrReadonly.held old (Z0 T)). }
  destruct (BankRead.classify j0 J) as [Y|[->|[->|[[a U]|[c [F W]]]]]].
  - exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
  - exact (proj1 B).
  - exact (proj2 B).
  - refine (proj2 (CsrExact.exact_bank _ _ _ _ L A) _ j0 a U).
    intros n z K0 S. unfold effect. fold st. destruct (LoadDecode.accepted st) eqn:E0;
      [pose proof (quiet_effect st (Q eq_refl)) as Y;unfold effect in Y;now rewrite E0 in Y|reflexivity].
  - apply (CsrRoute.on_trace _ _ _ _ _ _ L (validated _ _ W) ltac:(lia)).
    apply PhysicalCsr.transfer. apply (BankStep.transition_at _ _ _ _ _ _ _ _ L A W F).
    change (BankStep.agree old st i c). unfold BankStep.agree,CsrReadonly.write.
    rewrite (BankRead.off st _ Q). destruct (terminal st i) eqn:E0;[rewrite (Z0 eq_refl)|];constructor.
Qed.
Lemma enable : passes st 38 /\ passes st 50.
Proof.

 pose proof (quiet Z) as U.
 pose proof (proj2 (CsrNormalMasks.transitions _ _ _ _ L A)) as Y. fold old st i in Y.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (passes st 38 <-> passes st 50) in Alias.
 enough (P:passes st 38) by exact (conj P (proj1 Alias P)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
 unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes,CsrReadonly.write.
 rewrite !(BankRead.off st _ U). destruct (terminal st i) eqn:T;[rewrite (stopped Z)|];discriminate.
Qed.
Lemma masks :
 (passes st 37 <-> CsrPathExact.required env s j i) /\ (passes st 51 <-> CsrPathExact.required env s j i).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) as Alias.
 change (passes st 37 <-> passes st 51) in Alias. rewrite <-Alias.
 enough (X:passes st 37 <-> CsrPathExact.required env s j i) by exact (conj X X).

 pose proof (quiet Z) as U.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 37 bank37 i A ltac:(lia) pin37 Bound (R _ (proj1 pin37))).
 pose proof (PipelineSeipDelta.reference _ _ _ _ L E (BankRead.off st _ U) (BankRead.off st _ U)) as Ref.
 fold st in Ref. change (sampled st i bank37=word st 100545 <-> CsrPathExact.required env s j i).
 pose proof (CsrPathExact.bridge _ _ _ _ L E) as Eq. fold i old st in Eq. rewrite Ref,<- Eq,<-CsrPathOrdinary.stable.
 change (sampled st i bank37) with (if terminal st i then word st 232787 else word st 232774).
 fold old st i. destruct (terminal st i) eqn:T.
 - pose proof (TrapNextSeip.captured_iff _ _ _ _ L (stopped Z)) as X.
   fold old st in X. rewrite X. tauto.
 - split;[intros _ B;discriminate|reflexivity].
Qed.
Theorem bank n : PipelineSeipPassive.scope n ->
 (passes st n <-> ((n=37%nat \/ n=51%nat) -> CsrPathExact.required env s j i)).
Proof.
 intros [B|[->|[->|[->| ->]]]].
 - split;[intros _ R;unfold BankRead.checked in B;lia|intro;exact (held n B)].
 - rewrite (proj1 masks). intuition.
 - rewrite (proj2 masks). intuition.
 - split;[intros _ R;lia|intro;exact (proj1 enable)].
 - split;[intros _ R;lia|intro;exact (proj2 enable)].
Qed.
End RegisterBank.
Theorem registers:control env s j ->
 ((forall n,(24<=n<=61)%nat -> passes st n) <-> fields env s j i).
Proof.
 intro Z. destruct (classified Z) as [N [C [M [P [Y [V W]]]]]].
 pose proof (bank Z) as B.
 pose proof (quiet Z) as H.
 destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (PipelineTrapFields.epc _ _ _ _ L E I S0 N C M) as Ep.
 pose proof (PipelineTrapFields.cause _ _ _ _ L E I S0 N C M) as Ca.
 pose proof (PipelineTrapFields.tval _ _ _ _ L E I S0 N C M) as Tv.
 fold old st i in Ep,Ca,Tv,B,P,Y,V,W. split.
 - intro R. refine (conj (proj1 (proj1 Ep (conj (R 39%nat ltac:(lia)) (R 47%nat ltac:(lia)))))
   (conj (proj1 (proj1 Ca (conj (R 40%nat ltac:(lia)) (R 45%nat ltac:(lia)))))
    (conj (proj1 (proj1 Tv (conj (R 41%nat ltac:(lia)) (R 48%nat ltac:(lia)))))
      (proj1 (B 37%nat (or_intror (or_introl eq_refl))) (R 37%nat ltac:(lia)) (or_introl eq_refl))))).
 - intros (XE&XC&XT&XU) n R.
   destruct (proj2 Ep (conj XE (PipelineTrapFields.side d st _ _ D H))) as [G39 G47].
   destruct (proj2 Ca (conj XC (PipelineTrapFields.side d st _ _ D H))) as [G40 G45].
   destruct (proj2 Tv (conj XT (PipelineTrapFields.side d st _ _ D H))) as [G41 G48].
   destruct (PipelineTrapStatus.ports _ _ _ _ L A I S0 N C M) as [G33 G49]. fold st in G33,G49.
   assert (Cases:PipelineSeipPassive.scope n \/
     n=24%nat \/ n=25%nat \/ n=26%nat \/ n=27%nat \/ n=33%nat \/ n=49%nat \/
     n=39%nat \/ n=47%nat \/ n=40%nat \/ n=45%nat \/ n=41%nat \/ n=48%nat)
     by (unfold PipelineSeipPassive.scope,BankRead.checked;lia).
   destruct Cases as [F|F];[exact (proj2 (B _ F) (fun _=>XU))|].
   repeat destruct F as [F|F];subst n;assumption.
Qed.
Theorem core : TrapEffects.decoder old -> control env s j -> fields env s j i ->
 forall n,(17<=n<=61 \/ 67<=n<=70)%nat -> passes st n.
Proof.
 intros D Z X n R.
 destruct (le_dec 24 n),(le_dec n 61);try exact (proj2 (registers Z) X n ltac:(lia)).
 all:exact (TrapEffects.on_trace _ _ _ _ L (proj1 (proj2 (classified Z))) K D n ltac:(lia)).
Qed.
Theorem necessary:
 DutTrace.guarded old (nth 113 assert_ports (0,0)) -> PhysicalChecker.checked st ->
 control env s j /\ fields env s j i.
Proof.
 intros G Y.
 assert (Z:control env s j).
 { apply (proj1 (PipelineTrapTarget.exact _ _ _ _ L E I S0)).
   split;[exact G|]. unfold PipelineTrapTarget.controls.
   exact (conj (TrapNextEpc.port st 24 ltac:(lia) Y) (conj (TrapNextEpc.port st 25 ltac:(lia) Y) (conj (TrapNextEpc.port st 26 ltac:(lia) Y) (TrapNextEpc.port st 27 ltac:(lia) Y)))). }
 exact (conj Z (proj1 (registers Z) (fun n B=>TrapNextEpc.port st n ltac:(lia) Y))).
Qed.
End Step.
End PipelineTrapPassive.
