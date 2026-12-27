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
Module StqFastTypeQBHeldEnable.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import ExAluEnable.
Definition permitted st p := flag st 89879=false /\
 (flag st 236994=true -> flag st (id (overlap p))=false).
Lemma enabled d st p : observed d st -> wired p -> word st (id (valid p)) = 1 ->
 permitted st p -> flag st (id (en p)) = true.
Proof.
 intros H P V [F N]. destruct (flag st 236994) eqn:R;[|exact (ExAluEnable.enabled _ _ _ H P V F R)].
 specialize (N eq_refl). destruct P as (_ & _ & _ & W & O & _ & _ & _ & _ & _ & _ & K & L & G & A).
 pose proof (tap_bit _ _ H _ _ _ O) as Q. rewrite N in Q.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as C. rewrite R in C.
 pose proof (logical _ _ H _ _ _ true false K C Q) as T.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as B. rewrite F in B.
 pose proof (ArbKill.invert _ _ H 53168 288 67 _ _ ltac:(vm_compute;reflexivity) B) as J.
 pose proof (ArbKill.invert _ _ H _ _ _ _ false G T) as D.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as Y. rewrite V in Y.
 pose proof (logical _ _ H _ _ _ true true L Y J) as E.
 exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true A E D)).
Qed.
Lemma held st after p : PrfEdge.timing st after -> wired p ->
 flag st (id (ExAluEnable.held p))=true -> flag st (id (fire p))=false ->
 word after (id (valid p))=1.
Proof.
 intros (d & a & H & _ & R & J & U) (_ & _ & W & _ & _ & M & _ & B & C & D & F & _) V N.
 pose proof (tap_bit _ _ H _ _ _ W) as P. rewrite V in P.
 assert (E:PhysicalGuard.read d st (id (fire p)) false).
 { destruct (fire p) as [k i j] eqn:L. 
   pose proof (tap_bit _ _ H k i j ltac:(unfold drives in B;unfold located;cbn in B;rewrite B;split;reflexivity)) as Q.
   cbn [id] in N. rewrite N in Q. exact Q. }
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ true false C P E) as T.
 pose proof (masked_value _ _ H _ 1 _ true 1 D ltac:(lia) ltac:(lia) R T) as Z.
 rewrite (proj1 (typed _ _ H _ _ _ _ M)) in Z.
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as K.
 change (word after (id (valid p)) = word st (id (enable p))) in K.
 rewrite K. unfold word. rewrite Z. reflexivity.
Qed.
End StqFastTypeQBHeldEnable.
