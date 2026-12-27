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
Module StqFastTypeQBHeldMulRoute2.
Import StqFastTypeQBHeldMul2 StqFastTypeQBHeldDrain2 ExMulMask ExMulWinner ExMulInsert StqFastTypeQBHeldLong.
Lemma packet d st :
 observed d st -> good st -> flag st 56756=true ->
 StqWrite.cut (word st 53218) 101 7=word st 236951 /\ StqWrite.cut (word st 53218) 146 7=word st 236949.
Proof.
 intros H G D. assert (R:flag st 56729=true).
 { destruct (flag st 56729) eqn:P;[reflexivity|]. rewrite (proj1 (idle _ _ H G P)) in D. discriminate. }
 rewrite (winner53218 _ _ H D).
 pose proof (proj1 (proj2 row53216)) as V.
 rewrite (proj2 (proj2 (proj2 (StqFastTypeQBHeldRegister.project st packet53216 101 7 56752 40 V ltac:(vm_compute;intuition congruence))))),
   (proj2 (proj2 (proj2 (StqFastTypeQBHeldRegister.project st packet53216 146 7 56752 33 V ltac:(vm_compute;intuition congruence))))),
   (winner56752 _ _ H R).
 pose proof (proj1 (proj2 row56750)) as A.
 split.
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ 40 7 236951 H A ltac:(vm_compute;auto))))).
 - exact (proj2 (proj2 (proj2 (StqFastTypeQBHeldSlice.project _ _ _ 33 7 236949 H A ltac:(vm_compute;auto))))).
Qed.
Lemma trace init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQBHeldSlow.slow (fst(s j)) 2 ->
 begins s j 2.
Proof.
 intros L J D. change (flag (fst(s j)) 56756=true) in D.
 pose proof (proj1 (maintained _ _ _ _ L J)) as G.
 destruct (Frame.at_edge _ _ _ _ L) as [e E].
 destruct (packet _ _ E G D) as [X Y].
 pose proof (proj2 (clear _ _ E G) D) as M.
 destruct j as [|j];[lia|]. pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ U) as [N|[B N]].
 { pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L N ExMulReady.table2) as Z.
   change (word (fst(s(S j))) 236957=0) in Z. congruence. }
 pose proof (PrfEdge.running _ _ _ _ L N) as T.
 pose proof T as (d&h&H&_&R&Q&P).
 pose proof (proj1 (clear _ _ H (proj1 (maintained _ _ _ _ U B)))) as K.
 destruct (StqFastTypeQBHeldPush2.step _ _ H R K) as [_ W].
 pose proof ExMulReady.table2 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ Q P _ _ _ C) as F.
 change (word (fst(s(S j))) 236957=word (fst(s j)) 324039) in F.
 rewrite F,W in M. destruct (flag (fst(s j)) 56765) eqn:A;[|discriminate].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56765 325 115) (ReadZero.L 52825 296 97) (ReadZero.L 56764 322 696)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A)) as I.
 pose proof (ExMulAccept.push0 _ _ H ExMulAccept.p2 (or_intror eq_refl) ExMulAccept.valid2 A K) as W0.
 destruct (StqFastTypeQBHeldMulFf.emit _ _ slot20 236781 236764 H valid20 W0 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as [R0 R1].
 pose proof (StqFastTypeQBHeldMulFf.sample _ _ (ReadZero.L 324038 381 583) (ReadZero.L 56783 380 150) (ReadZero.L 56796 380 151) (ReadZero.L 236951 849 979)
    T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as U0.
 pose proof (proj1 (proj2 (ExMulCapture.p2 _ _ T))) as U1.
 destruct (StqFastTypeQBHeldUnit2.launch _ _ _ _ U B I) as (k&Z&EM&D0&D1&V).
 refine (link s (S j) 2 k j ltac:(lia) EM (eq_trans X (eq_trans U0 (eq_trans R0 D0)))
   (eq_trans Y (eq_trans U1 (eq_trans R1 D1))) V _).
 intros q O0. replace q with j by lia. exact (WbRobCommit.running _ _ _ _ U N).
Qed.
End StqFastTypeQBHeldMulRoute2.
