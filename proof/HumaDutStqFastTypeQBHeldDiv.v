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
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExDivTrace HumaDutExDivSign.
Module StqFastTypeQBHeldDiv.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

From Huma Require Import HumaDivControl.
Import ExDiv.
Definition dummy:=DC.Req 0 0 false false (0,0,false).
Lemma idle init env s k c a :
 DutTrace.legal init env s (S k) -> checks c -> ExDivWin.priority c a ->
 flag (fst(s k)) (id (done c))=true ->
 flag (fst(s(S k))) (id (busy c))=false.
Proof.
 intros L C P D. destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&_&R).
 destruct (control _ _ H c _ _ dummy (DC.load dummy) (0,0) C U R) as [V [_ [_ [B _]]]].
 pose proof (proj1 (ExDivWin.selected _ _ H c a P D)) as Y.
 unfold ExDivTrace.st in V,B,Y. rewrite V in D. rewrite B.
 unfold DC.busy_d,DC.accept. rewrite D.
 assert (X: DC.live (state (fst (s k)) c (DC.load dummy) (0,0))
    (drive (fst(s k)) c (ExDivTrace.rst env k) dummy)=true) by exact (proj1 (proj1 (andb_true_iff _ _) D)).
 rewrite X. unfold drive. cbn [DC.en DC.consume].
 change (pick (fst (s k)) 1 (t (winner c) 2 0)) with
  (StqWrite.cut (word (fst (s k)) (id (winner c))) 0 1).
 rewrite Y. destruct (ExDivTrace.rst env k),(flag (fst(s k)) (id (en c)));reflexivity.
Qed.
Lemma spent d st c :
 observed d st -> checks c -> flag st (id (busy c))=false ->
 flag st (id (done c))=false.
Proof.
 intros H (W&C&K&E&T&A&S&F&D&_) N.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ K)) as X.
 pose proof (tap_bit _ _ H _ _ _ W) as V. rewrite N in V.
 pose proof (logical _ _ H _ _ _ false _ S V X) as Z.
 assert (G:atwidth (finished c) 1).
 { unfold atwidth,located. unfold drives in F. rewrite F. split;reflexivity. }
 exact (ReadRoute.bit_value _ _ _ false (logical _ _ H _ _ _ false _ D Z (tap_bit _ _ H _ _ _ G))).
Qed.
Theorem free init env s k c a :
 DutTrace.legal init env s (S k) -> checks c -> ExDivWin.priority c a ->
 flag (fst(s k)) (id (done c))=true ->
 flag (fst(s(S k))) (id (done c))=false.
Proof.
 intros L C P D. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (spent _ _ _ H C (idle _ _ _ _ _ _ L C P D)).
Qed.
End StqFastTypeQBHeldDiv.
