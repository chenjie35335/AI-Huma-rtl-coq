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
Module StqFastTypeQBHeldUnit1.
Import ExMulMask.
Definition port:=ExAluEnable.Port (ReadZero.L 16463 418 14) (ReadZero.L 52811 507 278) (ReadZero.L 52791 419 716) (ReadZero.L 52792 509 756) (ReadZero.L 52794 355 266) (ReadZero.L 52795 511 519) (ReadZero.L 329594 513 588) (ReadZero.L 236731 849 759) (ReadZero.L 52784 100 107) (ReadZero.L 52785 105 897) (ReadZero.L 52786 295 39) (ReadZero.L 52788 110 377) (ReadZero.L 52789 296 95).
Definition path:=ExMulDispatch.Path (ReadZero.L 52796 651 527) (ReadZero.L 52797 743 661) (ReadZero.L 329593 744 741) (ReadZero.L 236706 849 734) (ReadZero.L 236726 849 754) (ReadZero.L 236728 849 756) (ReadZero.L 236714 849 742) (ReadZero.L 236718 849 746).
Definition fresh:=(Cat (Cat (Cat (pin 129240 442 384 32) (pin 129296 436 338 1)) (Cat (pin 129335 436 339 1) (pin 129349 433 23 32))) (Cat (Cat (Cat (sub 16463 418 14 165 158 7) (pin 333931 650 790 32)) (Cat (pin 331948 650 808 32) (Lit 3 0))) (Cat (Cat (sub 16463 418 14 165 131 6) (sub 16463 418 14 165 125 3)) (Cat (sub 16463 418 14 165 38 82) (sub 16463 418 14 165 0 26))))).
Definition old:=(Cat (Cat (Cat (Cat (pin 236721 849 749 32) (pin 236713 849 741 1)) (Cat (pin 236711 849 739 1) (pin 236712 849 740 32))) (Cat (Cat (Cat (pin 236706 849 734 7) (pin 236726 849 754 32)) (Cat (pin 236728 849 756 32) (pin 236707 849 735 1))) (Cat (Cat (pin 236708 849 736 1) (pin 236709 849 737 1)) (Cat (pin 236710 849 738 6) (pin 236717 849 745 1))))) (Cat (Cat (Cat (Cat (pin 236705 849 733 1) (pin 236724 849 752 1)) (Cat (pin 236725 849 753 1) (pin 236727 849 755 1))) (Cat (Cat (pin 236718 849 746 1) (pin 236714 849 742 3)) (Cat (pin 236715 849 743 7) (pin 236716 849 744 32)))) (Cat (Cat (Cat (pin 236703 849 731 5) (pin 236704 849 732 32)) (Cat (pin 236723 849 751 7) (pin 236730 849 758 6))) (Cat (Cat (pin 236729 849 757 1) (pin 236719 849 747 6)) (Cat (pin 236722 849 750 1) (pin 236720 849 748 5)))))).
Lemma wired:StqFastTypeQBHeldStage.circuit 1 port path fresh old (ReadZero.L 236723 849 751) (ReadZero.L 52793 352 187).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma launch init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52789=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 1)=true /\
 word (fst(s j)) 236723=CsrPathRowIssue.tag (fst(s k)) 1 /\
 word (fst(s j)) 236706=StqFastTypeQBHeldDest.dest (fst(s k)) 1 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&_).
 exists k. exact (conj K (conj F (conj A (conj B R)))).
Qed.
End StqFastTypeQBHeldUnit1.
