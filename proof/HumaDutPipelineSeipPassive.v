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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
From Huma Require Import HumaDutNormalBank HumaDutTrapNextSeip HumaDutCsrNormalAlias
 HumaDutSeip HumaDutCsrPrecise HumaDutCsrWrite HumaDutIrqCapture HumaDutIrqBits.
From Huma Require Import HumaDutCsrPathTerminal HumaDutCsrPathOrdinary HumaDutCsrPathCommand HumaDutRobDoneSpan
 HumaDutTrapNextEpc HumaDutTrapNextVector HumaDutTrapNextIrq HumaDutTrapNextAdmits.
From Huma Require Import HumaDutPipelineSeipOrigin HumaDutCsrPathExact HumaDutCsrPathCommit HumaDutKnownMismatch HumaDutCsrNormalHistory.

From Huma Require Import HumaDutPipelineSeipFailure HumaDutPipelineSeipContinuous HumaDutPipelineSeipDelta.
Module PipelineSeipPassive.
Import Sequential NormalBank PhysicalEvent CsrRoute.
Definition idle old := Grant.access old=false \/ flag old 235497=false.
Definition quiet (env:nat->State) (s:nat->IFF) j i:=
 (RobSpan.count (fst(s j))=S i -> idle (fst(s j))) /\
 (LoadDecode.accepted (fst(s(S j)))=true -> CsrRead.nonwrite (fetch env s j i)).
Definition scope n:=BankRead.checked n \/ n=37%nat \/ n=51%nat \/ n=38%nat \/ n=50%nat.
Lemma clear old : word old 89879=0 -> idle old.
Proof. intro W. left. unfold Grant.access,flag. rewrite W. change (0 =? 1) with false. rewrite andb_false_r. reflexivity. Qed.
Lemma ordinary env s j i:word (fst(s j)) 89879=0 -> fetch env s j i mod 128<>115 ->
 quiet env s j i.
Proof. intros F X. split;[intro;exact (clear _ F)|intro;exact (skip _ X)]. Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis Q:quiet env s j i.
Lemma passive : BankRead.passive st i.
Proof.
 unfold st,i. intro A. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 exact (proj2 Q A).
Qed.
Lemma idle_at : BankRead.idle old st i.
Proof.
 intros T G. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (proj1 Q (proj1 (CsrPathExact.terminal_iff _ _ _ _ L E) T)) as [D|D];[|exact D].
 unfold old in G. rewrite (Grant.grant _ _ H) in G. congruence.
Qed.
Lemma stopped : terminal st i=true -> flag old 57254=false.
Proof.
 intro T. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (BankRead.grant_value d old H). destruct (BankRead.grant old) eqn:G;
 [exact (idle_at T G)|reflexivity].
Qed.
Lemma enable : passes st 38 /\ passes st 50.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive) as U.
 pose proof (proj2 (CsrNormalMasks.transitions _ _ _ _ L A)) as Y. fold old st i in Y.
 pose proof (CsrAlias.aliases _ _ _ _ 38 50 L ltac:(right;left;reflexivity)) as Alias.
 change (passes st 38 <-> passes st 50) in Alias.
 enough (P:passes st 38) by exact (conj P (proj1 Alias P)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
 unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes,CsrReadonly.write.
 rewrite !(BankRead.off st _ U). destruct (terminal st i) eqn:T;[rewrite (stopped T)|];discriminate.
Qed.
Lemma masks :
 (passes st 37 <-> CsrPathExact.required env s j i) /\ (passes st 51 <-> CsrPathExact.required env s j i).
Proof.
 pose proof (CsrAlias.aliases _ _ _ _ 37 51 L ltac:(right;right;left;reflexivity)) as Alias.
 change (passes st 37 <-> passes st 51) in Alias. rewrite <-Alias.
 enough (X:passes st 37 <-> CsrPathExact.required env s j i) by exact (conj X X).
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive) as U.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [Bound R].
 rewrite (CsrPrecise.exact_value d st H 37 bank37 i A ltac:(lia) pin37 Bound (R _ (proj1 pin37))).
 pose proof (PipelineSeipDelta.reference _ _ _ _ L E (BankRead.off st _ U) (BankRead.off st _ U)) as Ref.
 fold st in Ref. change (sampled st i bank37=word st 100545 <-> CsrPathExact.required env s j i).
 pose proof (CsrPathExact.bridge _ _ _ _ L E) as Z. fold i old st in Z. rewrite Ref,<- Z,<-CsrPathOrdinary.stable.
 change (sampled st i bank37) with (if terminal st i then word st 232787 else word st 232774).
 fold old st i. destruct (terminal st i) eqn:T.
 - pose proof (TrapNextSeip.captured_iff _ _ _ _ L (stopped T)) as X.
   fold old st in X. rewrite X. tauto.
 - split;[intros _ B;discriminate|reflexivity].
Qed.
Theorem bank n : scope n ->
 (passes st n <-> ((n=37%nat \/ n=51%nat) -> CsrPathExact.required env s j i)).
Proof.
 intros [B|[->|[->|[->| ->]]]].
 - split;[intros _ R;unfold BankRead.checked in B;lia|intro;exact (BankRead.on_trace _ _ _ _ L idle_at passive n B)].
 - rewrite (proj1 masks). intuition.
 - rewrite (proj2 masks). intuition.
 - split;[intros _ R;lia|intro;exact (proj1 enable)].
 - split;[intros _ R;lia|intro;exact (proj2 enable)].
Qed.
Theorem stable : (RobSpan.count old=S i -> PipelineSeipContinuous.held env j) ->
 forall n,scope n -> passes st n.
Proof.
 intros H n R. apply (proj2 (bank n R)). intros _ T.
 exact (PipelineSeipContinuous.stable _ _ _ _ L E (H T)).
Qed.
End Trace.
End PipelineSeipPassive.
