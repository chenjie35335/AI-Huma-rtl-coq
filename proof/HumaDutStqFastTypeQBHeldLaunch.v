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

From Huma Require Import HumaDutStqFastTypeQBHeldRegister HumaDutWbRobCommit.
From Huma Require Import HumaDutStqFastTypeQBHeldStage.
Module StqFastTypeQBHeldLaunch.
Import ExMulMask ExMulCapture ExAluEnable StqFastTypeQBHeldFeedback.
Definition holds p block :=
 atwidth block 1 /\ drives (held p) 1 (la (op (en p)) (op block)).
Definition circuit l p path f t r block :=
 wired p /\ holds p block /\ id (issue p)=CsrPathRowLaunch.emit l /\
 ExMulDispatch.checked path /\ ExMulIssue.chosen (ExMulDispatch.pack path) (fire p) f t /\
 StqFastTypeQBHeldRegister.tied path f t r (GprIqLayout.arg l) 19 19 /\
 StqFastTypeQBHeldRegister.tied path f t (ExMulDispatch.dest path) (GprIqLayout.arg l) 184 158.

Lemma setup p : wired p -> StqFastTypeQBHeldStage.setup p.
Proof.
 intros (A&B&C&D&E&F&G&Z).
 exact (conj A (conj B (conj C (conj D (conj E (conj F (conj (width_of _ _ _ G) Z))))))).
Qed.
Lemma launch init env s j l p path f t r block :
 DutTrace.legal init env s j -> (0<j)%nat -> circuit l p path f t r block ->
 flag (fst(s j)) (id (valid p))=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit l)=true /\
 word (fst(s j)) (id r)=CsrPathRowIssue.tag (fst(s k)) l /\
 word (fst(s j)) (id (ExMulDispatch.dest path))=StqFastTypeQBHeldDest.dest (fst(s k)) l /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\
 flag (fst(s k)) (id (fire p))=true /\
 (forall q,(k<q<j)%nat -> flag (fst(s q)) (id (fire p))=false /\ flag (fst(s q)) (id (held p))=true).
Proof.
 intros L J [W R] E. exact (StqFastTypeQBHeldStage.launch _ _ _ _ l p path f t r block L J (conj (setup _ W) R) E).
Qed.
End StqFastTypeQBHeldLaunch.
