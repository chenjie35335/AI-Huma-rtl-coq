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
Module PipelineTrapCheck.
Local Open Scope Z_scope.
Definition control (env:nat->State) (s:nat->IFF) j:=
 let old:=fst(s j) in let st:=fst(s(S j)) in
 TrapNextReplay.failure s j=false /\ (IrqAllow.gs old=true \/ TrapNextAdmits.routing s j) /\
 flag st 99521=true /\ ModeNextTrap.aligned old st /\ PipelineTrapTarget.direct s j.
Definition fields (env:nat->State) (s:nat->IFF) j i :=
 let old:=fst(s j) in let st:=fst(s(S j)) in
 TrapNextEpc.aligned st /\ IrqVector.code old=ModeNextCause.exception st /\
 word old 57119=word st 83903 /\ CsrPathExact.required env s j i.
Definition inspect (env:nat->State) (s:nat->IFF) j i:=
 LoadDecode.accepted (fst(s(S j)))=true -> CsrRead.nonwrite (Sequential.fetch env s j i).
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
Lemma classified:control env s j ->
 TrapAgreement.mismatch old=false /\ CsrIrq.arbitration old st /\ ModeNextTrap.aligned old st /\
 PipelineTrapTarget.controls s j.
Proof.
 intro Z. destruct (proj2 (PipelineTrapTarget.exact _ _ _ _ L E I S0) Z) as [G U].
 pose proof (proj1 (TrapAgreement.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) G (proj1 (proj2 E))) as N.
 destruct U as [P [X [Y W]]].
 exact (conj N (conj (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E) (conj X Y))
   (conj (proj1 (proj2 (proj2 (proj2 Z)))) (conj P (conj X (conj Y W)))))).
Qed.
Hypothesis Q:inspect env s j i.
Lemma quiet:control env s j -> PipelineSeipPassive.quiet env s j i.
Proof.
 intro X. split;[|exact Q]. intro R. left.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p P].
 fold old. rewrite <- (Grant.grant p old P). exact (PipelineTrapBank.grant p old P I S0 (proj1 (classified X))).
Qed.
Theorem registers:control env s j ->
 ((forall n,(24<=n<=61)%nat -> passes st n) <-> fields env s j i).
Proof.
 intro Z. destruct (classified Z) as [N [C [M [P [Y [V W]]]]]].
 pose proof (quiet Z) as U.
 pose proof (PipelineSeipPassive.bank _ _ _ _ L E U) as B.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A (PipelineSeipPassive.passive _ _ _ _ L U)) as H.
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
Theorem checker:
 StqFastTypeQNoA.rv32im s j -> FrontTranslation.memory env s j ->
 FenceFetch.alignment old st i -> TrapEffects.decoder old ->
 (DutTrace.guarded old (nth 113 assert_ports (0,0)) /\ PhysicalChecker.checked st <->
  control env s j /\ fields env s j i).
Proof.
 intros N Mem O D. split;[intros [G Y];exact (necessary G Y)|].
 intros [Z X]. pose proof (proj1 (proj2 (classified Z))) as C.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 pose proof (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror R) Mem)))) as W.
 split.
 - exact (proj1 (proj2 (PipelineTrapTarget.exact _ _ _ _ L E I S0) Z)).
 - apply (PhysicalChecker.assemble _ _ _ _ L). intro Ev.
   split;[exact (proj2 (MatchRobPath.reduction _ _ _ _ L E) (proj1 (FrontRetired.reduce _ _ _ _ i P R)))|].
   split.
   + pose proof (WalkMode.refine _ _ _ _ L E C I (Refinement.translation_records _ _ _ _ L E W)) as V.
     pose proof (FetchValid.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E) as F.
     unfold WalkTrace.contract. fold old st in F. fold st i. rewrite F,I. exact V.
   + exact (conj (FenceFetch.contract _ _ _ _ L E O) (core D Z X)).
Qed.
End Step.
End PipelineTrapCheck.
