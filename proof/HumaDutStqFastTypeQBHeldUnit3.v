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

From Huma Require Import HumaDutStqFastTypeQBHeldStage.
Module StqFastTypeQBHeldUnit3.
Import ExMulMask.
Definition port:=ExAluEnable.Port (ReadZero.L 16780 454 354) (ReadZero.L 52884 507 348) (ReadZero.L 52863 456 354) (ReadZero.L 52864 510 78) (ReadZero.L 52866 355 268) (ReadZero.L 52867 511 587) (ReadZero.L 329569 513 656) (ReadZero.L 236847 849 875) (ReadZero.L 52856 100 111) (ReadZero.L 52857 105 901) (ReadZero.L 52858 295 43) (ReadZero.L 52860 110 381) (ReadZero.L 52861 296 99).
Definition path:=ExMulDispatch.Path (ReadZero.L 52868 651 531) (ReadZero.L 52869 743 665) (ReadZero.L 329568 744 745) (ReadZero.L 236822 849 850) (ReadZero.L 236842 849 870) (ReadZero.L 236844 849 872) (ReadZero.L 236830 849 858) (ReadZero.L 236834 849 862).
Definition fresh:=(Cat (Cat (Cat (pin 129476 473 262 32) (pin 129495 466 682 1)) (Cat (pin 129521 466 683 1) (pin 129535 465 33 32))) (Cat (Cat (Cat (sub 16780 454 354 165 158 7) (pin 333607 650 792 32)) (Cat (pin 331843 650 810 32) (Lit 3 0))) (Cat (Cat (sub 16780 454 354 165 131 6) (sub 16780 454 354 165 125 3)) (Cat (sub 16780 454 354 165 38 82) (sub 16780 454 354 165 0 26))))).
Definition old:=(Cat (Cat (Cat (Cat (pin 236837 849 865 32) (pin 236829 849 857 1)) (Cat (pin 236827 849 855 1) (pin 236828 849 856 32))) (Cat (Cat (Cat (pin 236822 849 850 7) (pin 236842 849 870 32)) (Cat (pin 236844 849 872 32) (pin 236823 849 851 1))) (Cat (Cat (pin 236824 849 852 1) (pin 236825 849 853 1)) (Cat (pin 236826 849 854 6) (pin 236833 849 861 1))))) (Cat (Cat (Cat (Cat (pin 236821 849 849 1) (pin 236840 849 868 1)) (Cat (pin 236841 849 869 1) (pin 236843 849 871 1))) (Cat (Cat (pin 236834 849 862 1) (pin 236830 849 858 3)) (Cat (pin 236831 849 859 7) (pin 236832 849 860 32)))) (Cat (Cat (Cat (pin 236819 849 847 5) (pin 236820 849 848 32)) (Cat (pin 236839 849 867 7) (pin 236846 849 874 6))) (Cat (Cat (pin 236845 849 873 1) (pin 236835 849 863 6)) (Cat (pin 236838 849 866 1) (pin 236836 849 864 5)))))).
Lemma wired:StqFastTypeQBHeldStage.circuit 3 port path fresh old (ReadZero.L 236839 849 867) (ReadZero.L 52865 352 189).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma launch init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52861=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 3)=true /\
 word (fst(s j)) 236839=CsrPathRowIssue.tag (fst(s k)) 3 /\
 word (fst(s j)) 236822=StqFastTypeQBHeldDest.dest (fst(s k)) 3 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&_).
 exists k. exact (conj K (conj F (conj A (conj B R)))).
Qed.
End StqFastTypeQBHeldUnit3.
