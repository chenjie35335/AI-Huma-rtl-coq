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

From Huma Require Import HumaDutStqFastTypeQBWakeCsrLate HumaDutGprIqLayout HumaDutGprIqOneHot
 HumaDutGprIqDispatch HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldClear
 HumaDutCsrPathRowRead HumaDutPtwNextOneHot HumaDutReclaim.
Module StqFastTypeQBWakeCsrOrder.
Import CsrPathRowLaunch CsrPathRowIssue StqDataTag GprIqLayout.
Definition ready st i:=Z.testbit (word st 15893) (Z.of_nat i).
Lemma picked d st i :
 observed d st -> (i<64)%nat -> pick st 1 (take O i)=1 ->
 ready st i=true /\ forall h,(h<i)%nat -> ready st h=false.
Proof.
 intros H I A. apply Z.eqb_eq in A.
 change ((bitSlice (word st (id (GprIqOneHot.out O))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in A.
 rewrite Reclaim.extract,(GprIqOneHot.data _ _ O H ltac:(lia)),Z.land_spec,Z.mod_pow2_bits_low in A by lia.
 apply andb_true_iff in A as [B C]. split;[exact B|].
 intros h J. exact (PtwOneHot.least _ (Z.of_nat h) (Z.of_nat i) ltac:(lia) B C).
Qed.
Lemma earlier init env s t p q i :
 DutTrace.legal init env s p -> (S t<q<p)%nat -> entry s t p O i ->
 flag (fst(s q)) 52741=true ->
 ready (fst(s q)) i=false \/ exists h,(h<i)%nat /\ ready (fst(s q)) h=true.
Proof.
 intros L Q [[T [I U]] [_ Y]] M.
 destruct (Frame.at_edge _ _ _ _ L) as [a J].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [d H].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 52741 509 439) (ReadZero.L 52775 507 242)
   (ReadZero.L 52740 402 350) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M)) as E.
 destruct (CsrPathRowLaunch.selected _ _ O H ltac:(lia) E) as [h [B K]].
 destruct (picked _ _ _ H B K) as [R F].
 destruct (Nat.lt_trichotomy h i) as [W|[W|W]];[right;exists h;auto| |left;exact (F i W)].
 subst h. pose proof (CsrPathRowRead.current _ _ O _ J ltac:(lia) I Y) as V.
 pose proof (StqFastTypeQBHeldOneIssue.retained _ _ _ q _ i L ltac:(lia) I V (fun r B0=>U r ltac:(lia))) as X.
 rewrite (StqFastTypeQBHeldClear.clear_set _ _ O _ H ltac:(lia) I E K) in X. discriminate.
Qed.
Definition local (s:nat->IFF) p :=
 forall t m i,entry s t p O i -> GprIqDispatch.placed (fst(s(S t))) m i ->
 (S(S t)<p)%nat -> forall q,(S t<q<p)%nat ->
 (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)) ->
 (ready (fst(s q)) i=false \/ exists h,(h<i)%nat /\ ready (fst(s q)) h=true) ->
 flag (fst(s q)) 52741=false.
Theorem reduce init env s p : DutTrace.legal init env s p ->
 local s p -> StqFastTypeQBWakeCsrLate.safe s p.
Proof.
 intros L D t m [i [V B]] T q Q G.
 destruct (flag (fst(s q)) 52741) eqn:M;[|reflexivity].
 rewrite (D t m i V B T q Q G (earlier _ _ _ _ _ _ _ L Q V M)) in M. discriminate.
Qed.
End StqFastTypeQBWakeCsrOrder.
