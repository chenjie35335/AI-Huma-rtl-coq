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

From Huma Require Import HumaDutStqFastTypeQBWakeCsrLate HumaDutStqFastTypeQBWakeCsrOrder
 HumaDutRobDoneBase HumaDutStqFastTypeQBWakeCsrRank HumaDutGprIqLayout HumaDutGprIqOneHot HumaDutGprIqDispatch.
Module StqFastTypeQBWakeCsrSlot.
Import CsrPathRowIssue StqFastTypeQBWakeCsrRank StqFastTypeQBWakeCsrOrder CsrNormalSlotMux CsrNormalSlotHistory StqDataTag.
Lemma order init env s t p i :
 DutTrace.legal init env s p -> load (fst(s p))=true -> entry s t p O i ->
 MatchDecodeBus.powered (env(S t))=true /\ Done.count (fst(s(S t)))=0 /\
 free_at (fst(s(S t))) i=true /\ forall h,(h<i)%nat -> free_at (fst(s(S t))) h=false.
Proof.
 intros L Load [[T [I U]] [F A]].
 destruct (Frame.at_edge _ _ _ _ L) as [d D].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ D)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O L ltac:(lia) ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (b&m&[h [[[B [W V]] [R X]] P]]&G&Y&_&Run).
 pose proof (proj2 (GprIqOneHot.selected _ _ O i D ltac:(lia) I A) h W) as Z.
 rewrite X in Z. destruct (Nat.eqb_spec i h) as [<-|];[|discriminate].
 assert (Q:b=t).
 { destruct (Nat.lt_trichotomy b t) as [K|[K|K]];[|exact K|].
   - rewrite (V (S t) ltac:(lia)) in F. discriminate.
   - rewrite (U (S b) ltac:(lia)) in R. discriminate. }
 subst b.
 destruct (CsrPathSerialType.sent _ _ _ t m p L ltac:(lia) (proj1 Y)
    (fun q V0=>proj2 (proj2 (Run q V0))) G Load) as [Op _].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [f J].
 split;[exact (proj1 (Run (S t) ltac:(lia)))|]. split;[exact (proj1 (CsrPathSerialFirst.first _ _ J _ Y Op))|].
 exact (StqFastTypeQBWakeCsrRank.first _ _ _ _ J I Y (proj2 (CsrPathSerialFirst.first _ _ J _ Y Op)) P).
Qed.
Definition safe (s:nat->IFF) p :=
 forall t i,entry s t p O i -> (S(S t)<p)%nat ->
 free_at (fst(s(S t))) i=true -> forall q,(S t<q<p)%nat ->
 (p=S q \/ (p=S(S q) /\ flag (fst(s(S q))) 52756=true)) ->
 (ready (fst(s q)) i=false \/ exists h,(h<i)%nat /\ free_at (fst(s(S t))) h=false /\ ready (fst(s q)) h=true) ->
 flag (fst(s q)) 52741=false.
Lemma reduce init env s p :
 DutTrace.legal init env s p -> load (fst(s p))=true -> safe s p -> StqFastTypeQBWakeCsrLate.safe s p.
Proof.
 intros L Y G. apply (StqFastTypeQBWakeCsrOrder.reduce _ _ _ _ L).
 intros t m i V _ T q Q B W.
 destruct (order _ _ _ _ _ _ L Y V) as [_ [_ [E F]]].
 apply (G t i V T E q Q B). destruct W as [W|[h [I H]]];[auto|right;exists h;auto].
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
 exact (StqFastTypeQBWakeCsrLate.priority _ _ _ _ _ L N B G
    (reduce _ _ _ _ (prefix _ _ _ _ _ L (Nat.lt_le_incl _ _ T)) Load X)).
Qed.
End StqFastTypeQBWakeCsrSlot.
