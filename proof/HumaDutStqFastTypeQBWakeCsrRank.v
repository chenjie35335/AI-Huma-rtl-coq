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

From Huma Require Import HumaDutGprIqRequest HumaDutGprIqCount HumaDutRobDoneTally HumaDutRobDoneEnqueue
 HumaDutStq HumaDutStqUpdate HumaDutGprIqLayout HumaDutGprIqOneHot HumaDutGprIqMask HumaDutGprIqDispatch
 HumaDutGprIqOrder HumaDutGprIqExclusive HumaDutPtwNextOneHot HumaDutReclaim HumaDutMatchFtqLogic.
Module StqFastTypeQBWakeCsrRank.
Section R.
Import Stq StqWrite GprIqRank.
Context {d st:State} (H:observed d st).
Lemma inactive i : (i<7)%nat -> RobTally.offer st i=false -> req st i=false.
Proof.
 intros I O. destruct (GprIqRequest.ports i ltac:(lia)) as (_ & F & _ & G).
 assert (R:PhysicalGuard.read d st (Stq.id (source i)) false).
 { apply (compute _ _ H _ _ _ _ _ _ (G I)). unfold GprIqRequest.gate,ev,RV.resize,RV.cast. cbn [evalExpr].
   pose proof (RobTally.offered d st H i ltac:(lia)) as Y. rewrite O in Y.
   unfold ev in Y. rewrite Y. unfold ref,node. cbn [evalExpr].
   pose proof (flagbit d st H _ F) as Z. unfold PhysicalGuard.read in Z. rewrite Z.
   destruct (flag_of st (GprIqRequest.fire i));reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ R).
Qed.
Lemma rank_zero m : RobEnqueue.active st m -> RobEnqueue.rank st m=0 -> rank st m=0.
Proof.
 intros A X. rewrite (RobEnqueue.rank_value _ _ H m A) in X. destruct A as [B _].
 unfold rank. induction m as [|m IH];[reflexivity|].
 cbn [RobTally.tally] in X|-*. pose proof (RobTally.range (RobTally.offer st) m) as N.
 destruct (RobTally.offer st m) eqn:O;[cbn [Z.b2z] in X;lia|].
 rewrite (inactive m ltac:(lia) O),IH;cbn [Z.b2z] in *;lia.
Qed.
End R.
Import Select GprIqLayout GprIqMask MatchFtqBus GprIqExclusive.
Definition free_at st i:=Z.testbit (word st 17258) (Z.of_nat i).
Lemma low d st : observed d st -> word st 17213= (-word st 17258) mod 2^64.
Proof.
 intro H. set (x:=word st 17258).
 assert (F:atwidth (free O) 64) by (vm_compute;auto).
 assert (A:row_at cells 524 526 = Some (assignment 17212 64 (VExprUniOp VUniNeg (RV.resize 64 (node 17258))))) by (vm_compute;reflexivity).
 assert (B:row_at cells 526 254 = Some (assignment 17213 64 (VExprBinOp VBinAdd (node 17212) (RV.lit 64 1)))) by (vm_compute;reflexivity).
 destruct (PhysicalPc.get d st H _ _ _ _ F) as [W V]. change (0<=x<2^64) in W. change (rd d st 17258=value 64 x) in V.
 assert (N:rd d st 17212=value 64 (2^64-1-x)).
 { apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[lia|lia|].
    exact (proj2 (MatchFtqBus.invert d st 64 (RV.resize 64 (node 17258)) x
     (conj W (Pack.resize_same d st 64 (node 17258) x ltac:(lia) W V)))). }
 assert (Y:good d st 64 (node 17213) ((-x) mod 2^64)).
 { assert (R:0<=(-x) mod 2^64<2^64) by (apply Z.mod_pos_bound;lia).
   split;[exact R|]. apply (compute _ _ H _ _ _ _ _ _ B).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in N. rewrite N.
   change (value 64 (Z.land ((((2^64-1-x) mod 2^64+1) mod 2^64) mod 2^64) (Z.ones 64))=value 64 ((-x) mod 2^64)).
   rewrite Z.land_ones,!Z.mod_mod by lia. rewrite (Z.mod_small (2^64-1-x) (2^64)) by lia.
   replace (2^64-1-x+1) with (-x+1*2^64) by lia. rewrite Z.mod_add by lia. reflexivity. }

 exact (same d st 17213 64 _ Y).
Qed.
Theorem first d st m i : observed d st -> (i<64)%nat -> RobEnqueue.active st m ->
 RobEnqueue.rank st m=0 -> GprIqDispatch.placed st m i ->
 free_at st i=true /\ forall h,(h<i)%nat -> free_at st h=false.
Proof.
 intros H I A K G. unfold GprIqDispatch.placed in G. rewrite (rank_zero H m A K) in G.
 change (bitSlice (word st (id (pin O))) (Z.of_nat i) (Z.of_nat i+1)=1) in G.
 apply Z.eqb_eq in G. rewrite Reclaim.extract,(same _ _ _ _ _ (GprIqOrder.sent _ _ H O ltac:(lia))),!Z.land_spec in G by lia.
 apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [X Y].
 change (Z.testbit (word st 17213) (Z.of_nat i)=true) in Y.
 rewrite (low _ _ H),Z.mod_pow2_bits_low in Y by lia.
 split;[exact X|]. intros h B. exact (PtwOneHot.least _ (Z.of_nat h) (Z.of_nat i) ltac:(lia) X Y).
Qed.
End StqFastTypeQBWakeCsrRank.
