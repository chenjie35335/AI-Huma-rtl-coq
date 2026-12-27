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
Module StqFastTypeQBHeldUnit2.
Import ExMulMask.
Definition port:=ExAluEnable.Port (ReadZero.L 16623 439 474) (ReadZero.L 52847 507 313) (ReadZero.L 52827 442 289) (ReadZero.L 52828 509 1070) (ReadZero.L 52830 378 26) (ReadZero.L 52831 511 553) (ReadZero.L 329580 513 622) (ReadZero.L 236789 849 817) (ReadZero.L 52820 100 109) (ReadZero.L 52821 105 899) (ReadZero.L 52822 295 41) (ReadZero.L 52824 110 379) (ReadZero.L 52825 296 97).
Definition path:=ExMulDispatch.Path (ReadZero.L 52832 651 529) (ReadZero.L 52833 743 663) (ReadZero.L 329579 744 743) (ReadZero.L 236764 849 792) (ReadZero.L 236784 849 812) (ReadZero.L 236786 849 814) (ReadZero.L 236772 849 800) (ReadZero.L 236776 849 804).
Definition fresh:=(Cat (Cat (Cat (pin 129386 456 449 32) (pin 129409 452 643 1)) (Cat (pin 129424 452 644 1) (pin 129436 451 603 32))) (Cat (Cat (Cat (sub 16623 439 474 165 158 7) (pin 333694 650 791 32)) (Cat (pin 331898 650 809 32) (Lit 3 0))) (Cat (Cat (sub 16623 439 474 165 131 6) (sub 16623 439 474 165 125 3)) (Cat (sub 16623 439 474 165 38 82) (sub 16623 439 474 165 0 26))))).
Definition old:=(Cat (Cat (Cat (Cat (pin 236779 849 807 32) (pin 236771 849 799 1)) (Cat (pin 236769 849 797 1) (pin 236770 849 798 32))) (Cat (Cat (Cat (pin 236764 849 792 7) (pin 236784 849 812 32)) (Cat (pin 236786 849 814 32) (pin 236765 849 793 1))) (Cat (Cat (pin 236766 849 794 1) (pin 236767 849 795 1)) (Cat (pin 236768 849 796 6) (pin 236775 849 803 1))))) (Cat (Cat (Cat (Cat (pin 236763 849 791 1) (pin 236782 849 810 1)) (Cat (pin 236783 849 811 1) (pin 236785 849 813 1))) (Cat (Cat (pin 236776 849 804 1) (pin 236772 849 800 3)) (Cat (pin 236773 849 801 7) (pin 236774 849 802 32)))) (Cat (Cat (Cat (pin 236761 849 789 5) (pin 236762 849 790 32)) (Cat (pin 236781 849 809 7) (pin 236788 849 816 6))) (Cat (Cat (pin 236787 849 815 1) (pin 236777 849 805 6)) (Cat (pin 236780 849 808 1) (pin 236778 849 806 5)))))).
Lemma wired:StqFastTypeQBHeldStage.circuit 2 port path fresh old (ReadZero.L 236781 849 809) (ReadZero.L 52829 365 119).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma launch init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52825=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 2)=true /\
 word (fst(s j)) 236781=CsrPathRowIssue.tag (fst(s k)) 2 /\
 word (fst(s j)) 236764=StqFastTypeQBHeldDest.dest (fst(s k)) 2 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&_).
 exists k. exact (conj K (conj F (conj A (conj B R)))).
Qed.
End StqFastTypeQBHeldUnit2.
