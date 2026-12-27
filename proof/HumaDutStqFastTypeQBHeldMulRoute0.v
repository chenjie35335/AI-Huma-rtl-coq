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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2
 HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldDrain2 HumaDutStqFastTypeQBHeldPush0 HumaDutStqFastTypeQBHeldPush2
 HumaDutExMulReady HumaDutExMulAccept HumaDutExMulInsert HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldUnit2
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldSlow HumaDutStqFastTypeQBHeldSelectAlu HumaDutWbRobCommit.

From Huma Require Import HumaDutStqFastTypeQBHeldMulFf.
Module StqFastTypeQBHeldMulRoute0.
Import StqFastTypeQBHeldMul0 StqFastTypeQBHeldDrain0 ExMulMask ExMulWinner ExMulInsert StqFastTypeQBHeldLong.
Lemma packet d st :
 observed d st -> good st -> flag st 56672=true ->
 StqWrite.cut (word st 53201) 101 7=word st 236938 /\ StqWrite.cut (word st 53201) 146 7=word st 236936.
Proof.
 intros H G D. assert (R:flag st 56645=true).
 { destruct (flag st 56645) eqn:P;[reflexivity|]. rewrite (proj1 (idle _ _ H G P)) in D. discriminate. }
 rewrite (winner53201 _ _ H D).
 pose proof (proj1 (proj2 row53197)) as V.
 rewrite (proj2 (proj2 (proj2 (StqFastTypeQBHeldRegister.project st packet53197 101 7 56669 40 V ltac:(vm_compute;intuition congruence))))),
   (proj2 (proj2 (proj2 (StqFastTypeQBHeldRegister.project st packet53197 146 7 56669 33 V ltac:(vm_compute;intuition congruence))))),
   (winner56669 _ _ H R).
 pose proof (proj1 (proj2 row56667)) as A.
 split.
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ 40 7 236938 H A ltac:(vm_compute;auto))))).
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ 33 7 236936 H A ltac:(vm_compute;auto))))).
Qed.
Lemma trace init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQBHeldSlow.slow (fst(s j)) 0 ->
 begins s j 0.
Proof.
 intros L J D. change (flag (fst(s j)) 56672=true) in D.
 pose proof (proj1 (maintained _ _ _ _ L J)) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 destruct (packet _ _ E G D) as [X Y].
 pose proof (proj2 (clear _ _ E G) D) as M.
 destruct j as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ U) as [N|[B N]].
 { pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L N ExMulReady.table0) as Z.
   change (word (fst(s(S j))) 236944=0) in Z. congruence. }
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush0.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table0 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236944=word (fst(s j)) 324379) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56683) eqn:A;[|discriminate].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56683 325 113) (ReadZero.L 52738 296 92) (ReadZero.L 56682 322 694)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A)) as I.
 pose proof (ExMulAccept.push0 _ _ H ExMulAccept.p0 (or_introl eq_refl) ExMulAccept.valid0 A K) as W0.
 destruct (StqFastTypeQBHeldMulFf.emit _ _ slot00 236259 236242 H valid00 W0 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as [R0 R1].
 pose proof (StqFastTypeQBHeldMulFf.sample _ _ (ReadZero.L 324378 381 580) (ReadZero.L 56699 380 147) (ReadZero.L 56711 380 148) (ReadZero.L 236938 849 966)
    T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as U0.
 pose proof (proj1 (proj2 (ExMulCapture.p0 _ _ T))) as U1.
 destruct (StqFastTypeQBHeldUnit0.launch _ _ _ _ U B I) as (k&Z&EM&D0&D1&V).
 refine (link s (S j) 0 k j ltac:(lia) EM (eq_trans X (eq_trans U0 (eq_trans R0 D0)))
   (eq_trans Y (eq_trans U1 (eq_trans R1 D1))) V _).
 intros q O0. replace q with j by lia. exact (WbRobCommit.running _ _ _ _ U N).
Qed.
End StqFastTypeQBHeldMulRoute0.
