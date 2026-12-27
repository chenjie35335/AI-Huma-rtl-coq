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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulReady HumaDutExMulInsert.
Module StqFastTypeQBHeldFirst.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Lemma reset init env s t p :
 DutTrace.legal init env s (S t) -> DutTrace.signal (env t) reset_n_id 1 0 ->
 ExMulReady.table p -> word (fst (s (S t))) (id (ExMulReady.valid_q p))=0.
Proof.
 intros L R (V & W & A & C & _).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 set (st:=fst (s t)) in *.
 assert (I : rd d st 2 = value 1 (Z.b2z false)) by exact (eq_trans (X _ _ _ Retire.reset_row) (proj2 R)).
 assert (B: atwidth (ExMulReady.valid0 p) 1).
 { unfold atwidth,located,drives in *. rewrite V. split;reflexivity. }
 pose proof (join_value d st 1 1 (op (ExMulReady.valid1 p)) (op (ExMulReady.valid0 p))
   (Z.b2z (flag st (id (ExMulReady.valid1 p)))) (Z.b2z (flag st (id (ExMulReady.valid0 p))))
   ltac:(lia) ltac:(lia) (tap_bit _ _ H _ _ _ W) (tap_bit _ _ H _ _ _ B)) as Z.
 pose proof (masked_value d st H _ 2 _ false _ A ltac:(lia) (bound _ _ 1 1 ltac:(lia) ltac:(lia)) I Z) as Z1.
 pose proof (Capture.capture _ _ _ O U _ _ _ C) as Q.
 change (word (fst (s (S t))) (id (ExMulReady.valid_q p))=word st (id (ExMulReady.valid_in p))) in Q.
 assert (DC:atwidth (ExMulReady.valid_in p) 2) by exact (proj1 (proj1 (proj2 (proj2 C)))).
 rewrite (proj1 (typed _ _ H _ _ _ _ DC)) in Z1.
 rewrite Q. unfold word. rewrite Z1. reflexivity.
Qed.
Lemma cases init env s t : DutTrace.legal init env s t ->
 DutTrace.signal (env t) reset_n_id 1 0 \/ ((0<t)%nat /\ DutTrace.signal (env t) reset_n_id 1 1).
Proof.
 intro L. destruct t as [|t].
 - destruct L as (m&ins&outs&rows&M&I&O1&R&S&T&_). now left.
 - destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X Y]]].
   destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
   destruct b;[right;split;[lia|]|left];split;try lia;exact V.
Qed.
End StqFastTypeQBHeldFirst.
