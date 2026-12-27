From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldCarry0 HumaDutStqFastTypeQBHeldPush0 HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotFields HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer HumaDutCsrPathResult
 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldStage
 HumaDutMatchDecodeBus HumaDutRobDoneGrant HumaDutStqFastGate HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrConflict HumaDutStqFastTypeQBWakeCsrOrigin
 HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBWakePlans.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrRecent HumaDutStqFastTypeQBWakeCsrWindow
 HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutNpcDeepLdIqReturn HumaDutStqFastTypeQPlain
 HumaDutRobDoneBase HumaDutStqDataTag HumaDutCsrPathRowLaunch HumaDutCsrPathRowIssue
 HumaDutStqFastTypeQBHeldSpan HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType HumaDutCsrPathRowHistory.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrSlot HumaDutStqFastTypeQBWakeCsrOrder
 HumaDutStqFastTypeQBWakeCsrEmpty HumaDutStqFastTypeQBWakeCsrVacant.
Module StqFastTypeQBWakeCsrFirst.
Import CsrPathRowIssue CsrNormalSlotMux CsrNormalSlotHistory StqDataTag StqFastTypeQBWakeCsrOrder.
Theorem first init env s t p i :
 DutTrace.legal init env s p -> StqFastTypeQPlain.no_atomic s p ->
 load (fst(s p))=true -> entry s t p O i -> i=O.
Proof.
 intros L N Y V.
 destruct (StqFastTypeQBWakeCsrSlot.order _ _ _ _ _ _ L Y V) as [P [B [_ F]]].
 pose proof (proj1 (proj1 V)) as T.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d H].
 destruct (Nat.eq_dec i O);[assumption|].
 pose proof (StqFastTypeQBWakeCsrEmpty.vacant _ _ _ _ Q (fun a m A=>N a m ltac:(lia)) ltac:(lia) P B O ltac:(lia)) as X.
 specialize (F O ltac:(lia)). rewrite (StqFastTypeQBWakeCsrVacant.free _ _ O H ltac:(lia) X) in F. discriminate.
Qed.
Definition safe s p := forall t,entry s t p O O -> (S(S t)<p)%nat ->
 forall q,(S t<q<p)%nat -> (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)) ->
 ready (fst(s q)) O=false -> flag (fst(s q)) 52741=false.
Lemma reduce init env s p :
 DutTrace.legal init env s p -> StqFastTypeQPlain.no_atomic s p ->
 load (fst(s p))=true -> safe s p -> StqFastTypeQBWakeCsrSlot.safe s p.
Proof.
 intros L N V G t i R T _ q Q M B.
 pose proof (first _ _ _ _ _ _ L N V R). subst i.
 destruct B as [B|[h [B _]]];[exact (G t R T q Q M B)|lia].
Qed.
Theorem priority init env s j v :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j -> (0<j)%nat ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 safe s (last_load s j) ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L N B G X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H (StqFastGate.grant24 _ _ _ H G)) as V.
 destruct (CsrNormalSlotHistory.past _ _ _ _ L ltac:(lia) V) as [T [Load _]].
 exact (StqFastTypeQBWakeCsrSlot.priority _ _ _ _ _ L N B G
    (reduce _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) (fun a m A=>N a m ltac:(lia)) Load X)).
Qed.
End StqFastTypeQBWakeCsrFirst.
