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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
From Huma Require Import HumaDutShiftRef HumaDutShiftBits.
Module ShiftPack.
Import ShiftBits ExMulMask ExAluTree StatusBits.
Definition one l:=Pin 1 (plain l 1).
Fixpoint collect n (f:Z->link) (i:Z):packet :=
 match n with
 | O=>one (f i)
 | S m=>Cat (collect m f (i+2^(Z.of_nat m))) (collect m f i)
 end.
Lemma size n f i : width (collect n f i)=2^(Z.of_nat n).
Proof.
 revert i. induction n;intro i;[reflexivity|].
 cbn [collect width]. rewrite !IHn,Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma at_bit st n f i j : 0<=j<2^(Z.of_nat n) ->
 Z.testbit (data st (collect n f i)) j = Z.testbit (word st (id (f (i+j)))) 0.
Proof.
 revert i j. induction n;intros i j J.
 - change (0<=j<1) in J. replace j with 0 by lia. rewrite Z.add_0_r. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r in J by lia.
   cbn [collect data]. rewrite !size,part_bit by lia.
   destruct (j <? 2^Z.of_nat n) eqn:T.
   + apply Z.ltb_lt in T. apply IHn;lia.
   + apply Z.ltb_ge in T. rewrite IHn by lia.
     replace (i+2^Z.of_nat n+(j-2^Z.of_nat n)) with (i+j) by lia. reflexivity.
Qed.
Definition bank f:=collect 5 f 0.
Lemma bit_at st f i : 0<=i<32 ->
 Z.testbit (data st (bank f)) i=Z.testbit (word st (id (f i))) 0.
Proof. intro I. pose proof (at_bit st 5 f 0 i I) as E. now rewrite Z.add_0_l in E. Qed.
Lemma width32 f:width (bank f)=32.
Proof. unfold bank. apply (size 5). Qed.
End ShiftPack.
