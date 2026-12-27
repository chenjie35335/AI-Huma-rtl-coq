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
 HumaDutGprIqLayout HumaDutPipelineJoint HumaDutPipelineCoverage HumaDutNpcDeepLdIqReturn HumaDutStqFastTypeQPlain
 HumaDutRobDoneBase HumaDutStqDataTag HumaDutCsrPathRowLaunch HumaDutCsrPathRowIssue
 HumaDutStqFastTypeQBHeldSpan HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeWindow
 HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType HumaDutCsrPathRowHistory.

Module StqFastTypeQBWakeCsrLive.
Import MatchDecodeBus CsrPathRowIssue CsrPathRowLaunch StqDataTag.
Lemma issued init env s j k u :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<k<j)%nat -> (u<6)%nat -> powered (env k)=true -> flag (fst(s k)) (emit u)=true ->
 0<Done.count (fst(s k)) /\
 (powered (env(S k))=true -> 0<Done.count (fst(s(S k)))).
Proof.
 intros L N K U R E.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 set (n:=Z.to_nat (tag (fst(s k)) u)).
 assert (A:(n<128)%nat /\ tag (fst(s k)) u=Z.of_nat n).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg u))) as B.
   change (0<=tag (fst(s k)) u<128) in B. unfold n. lia. }
 destruct A as [X Y].
 pose proof (PipelineJoint.sufficient _ _ _ _ L N (proj1(PipelineCoverage.combined _ _ _ _ L N))) as T.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L N T k n u ltac:(lia) X U E Y R ltac:(lia)) as [_ [V W]].
 split;[destruct V as [x [B _]];lia|]. intro Z.
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as Q.
 destruct (StqFastTypeQBHeldSpan.ordinary _ _ _ H U E) as [I J].
 assert (G:NpcDeepLifeWait.survives (fst(s k)) n) by (unfold NpcDeepLifeWait.survives;rewrite J;discriminate).
 destruct (NpcDeepLifeWindow.advance _ _ _ _ _ Q (conj R I) V
   (NpcDeepLifeWait.retained _ _ _ _ _ Q (conj R I) Z G ltac:(intro D;rewrite D,Z.bits_0 in W;discriminate))) as [x [B _]]. lia.
Qed.
Lemma current init env s q :
 DutTrace.legal init env s (S q) -> flag (fst(s(S q))) 52738=true ->
 powered (env q)=true.
Proof.
 intros L M. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [X|[_ [_ R]]].
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (proj1 StqFastTypeQBHeldUnit0.wired) as U.
   pose proof (StqFastTypeQBHeldStage.live _ _ _ H U M) as V.
   rewrite (StqFastTypeQBHeldStage.reset _ _ _ _ _ L X U) in V. discriminate.
 - unfold powered,flag,word. change (sfind 2 (env q)=value 1 1) in R. now rewrite R.
Qed.
End StqFastTypeQBWakeCsrLive.
