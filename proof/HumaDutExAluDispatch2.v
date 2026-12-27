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
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath2 HumaDutExAluExecute2.
Module ExAluDispatch2.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire ExMulMask.
Definition port := ExAluEnable.Port (L 16623 439 474) (L 52847 507 313) (L 52848 442 291) (L 52849 509 1071) (L 52851 356 154) (L 52852 511 554) (L 329575 513 623) (L 236818 849 846) (L 52835 100 110) (L 52836 105 900) (L 52837 295 42) (L 52839 110 380) (L 52840 296 98).
Definition path := ExMulDispatch.Path (L 52853 651 530) (L 52854 743 664) (L 329574 744 744) (L 236793 849 821) (L 236813 849 841) (L 236815 849 843) (L 236801 849 829) (L 236805 849 833).
Definition more := ExAluIssue.Extra (L 236807 849 835) (L 236802 849 830) (L 236814 849 842) (L 236812 849 840) (L 236792 849 820).
Definition fresh := (Cat (Cat (Cat (pin 129386 456 449 32) (pin 129409 452 643 1)) (Cat (pin 129424 452 644 1) (pin 129436 451 603 32))) (Cat (Cat (Cat (sub 16623 439 474 165 158 7) (pin 333694 650 791 32)) (Cat (pin 331898 650 809 32) (Lit 3 0))) (Cat (Cat (sub 16623 439 474 165 131 6) (sub 16623 439 474 165 125 3)) (Cat (sub 16623 439 474 165 38 82) (sub 16623 439 474 165 0 26))))).
Definition old := (Cat (Cat (Cat (Cat (pin 236808 849 836 32) (pin 236800 849 828 1)) (Cat (pin 236798 849 826 1) (pin 236799 849 827 32))) (Cat (Cat (Cat (pin 236793 849 821 7) (pin 236813 849 841 32)) (Cat (pin 236815 849 843 32) (pin 236794 849 822 1))) (Cat (Cat (pin 236795 849 823 1) (pin 236796 849 824 1)) (Cat (pin 236797 849 825 6) (pin 236804 849 832 1))))) (Cat (Cat (Cat (Cat (pin 236792 849 820 1) (pin 236811 849 839 1)) (Cat (pin 236812 849 840 1) (pin 236814 849 842 1))) (Cat (Cat (pin 236805 849 833 1) (pin 236801 849 829 3)) (Cat (pin 236802 849 830 7) (pin 236803 849 831 32)))) (Cat (Cat (Cat (pin 236790 849 818 5) (pin 236791 849 819 32)) (Cat (pin 236810 849 838 7) (pin 236817 849 845 6))) (Cat (Cat (pin 236816 849 844 1) (pin 236806 849 834 6)) (Cat (pin 236809 849 837 1) (pin 236807 849 835 5)))))).
Lemma connection : ExAluEnable.wired port.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma captured : ExMulDispatch.checked path.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extra_fields : ExAluIssue.valid path more.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma chosen : ExMulIssue.chosen (L 52853 651 530) (L 52849 509 1071) fresh old.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem trace2 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let wb:=fst (snapshots (S (S j))) in
  let commit:=fst (snapshots (S k)) in let i:=Slots.slot (env (S k)) in
  let u:=word prev 16623 in let tag:=field u 158 7 in
  flag prev 52847=true -> field u 0 5=1 -> field u 114 3=ExAlu.code c ->
  field u 107 7=ExAlu.funct7 c -> field u 117 1=0 -> field u 118 1=0 ->
  field u 119 1=0 -> field u 126 1=1 ->
  flag st 56756=false -> flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  unique st tag lane2 -> retained env snapshots (S (S j)) k tag ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word prev 333694) (word prev 331898) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L R prev st wb commit i u tag I Ty F3 F7 Iw Imm Pc Den N Flush A B U T E O Z.
  pose proof (proj1 T) as Bound.
  pose proof (earlier _ _ _ _ (S j) L ltac:(lia)) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as Edge.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L1)) as [d H].
  destruct (ExAluEnable.pushed _ _ _ Edge connection (conj I Ty)) as [Fire Valid].
  destruct (ExMulPermit.no_flush _ _ J Flush) as [X0 X1].
  pose proof (ExAluEnable.enabled _ _ _ J connection Valid X0 X1) as En.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H chosen Fire) as S0.
  set (h:=data prev (match fresh with Cat q _ => q | q => q end)).
  change (word prev 52853 = ExMulIssue.packet257 h (word prev 333694) (word prev 331898) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333694) (word prev 331898) u
    (proj1 (PhysicalPc.get _ _ H 333694 32 650 791 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331898 32 650 809 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold st in Tag,X,Y,C,W,P,F,G,D,V. fold tag in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V. rewrite <- Tag in U,T. rewrite <- X,<- Y in O.
  exact (ExAluExecute2.trace2 _ _ _ _ _ c n L En N V Flush A B C F P W G
    ltac:(unfold flag;fold st;rewrite D;reflexivity) U T E O Z).
Qed.
End ExAluDispatch2.
