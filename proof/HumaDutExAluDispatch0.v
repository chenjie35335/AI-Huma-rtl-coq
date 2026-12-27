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
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath0 HumaDutExAluExecute0.
Module ExAluDispatch0.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire ExMulMask.
Definition port := ExAluEnable.Port (L 16304 395 28) (L 52775 507 242) (L 52755 402 351) (L 52756 509 440) (L 52758 356 149) (L 52759 511 480) (L 329605 513 551) (L 236586 849 614) (L 52748 100 105) (L 52749 105 895) (L 52750 295 37) (L 52752 110 375) (L 52753 296 93).
Definition path := ExMulDispatch.Path (L 52760 651 525) (L 52761 743 659) (L 329604 744 739) (L 236561 849 589) (L 236581 849 609) (L 236583 849 611) (L 236569 849 597) (L 236573 849 601).
Definition more := ExAluIssue.Extra (L 236575 849 603) (L 236570 849 598) (L 236582 849 610) (L 236580 849 608) (L 236560 849 588).
Definition fresh := (Cat (Cat (Cat (pin 129207 419 811 32) (pin 129211 416 424 1)) (Cat (pin 129221 416 425 1) (pin 129231 415 30 32))) (Cat (Cat (Cat (sub 16304 395 28 165 158 7) (pin 333944 650 789 32)) (Cat (pin 332044 650 807 32) (Lit 3 0))) (Cat (Cat (sub 16304 395 28 165 131 6) (sub 16304 395 28 165 125 3)) (Cat (sub 16304 395 28 165 38 82) (sub 16304 395 28 165 0 26))))).
Definition old := (Cat (Cat (Cat (Cat (pin 236576 849 604 32) (pin 236568 849 596 1)) (Cat (pin 236566 849 594 1) (pin 236567 849 595 32))) (Cat (Cat (Cat (pin 236561 849 589 7) (pin 236581 849 609 32)) (Cat (pin 236583 849 611 32) (pin 236562 849 590 1))) (Cat (Cat (pin 236563 849 591 1) (pin 236564 849 592 1)) (Cat (pin 236565 849 593 6) (pin 236572 849 600 1))))) (Cat (Cat (Cat (Cat (pin 236560 849 588 1) (pin 236579 849 607 1)) (Cat (pin 236580 849 608 1) (pin 236582 849 610 1))) (Cat (Cat (pin 236573 849 601 1) (pin 236569 849 597 3)) (Cat (pin 236570 849 598 7) (pin 236571 849 599 32)))) (Cat (Cat (Cat (pin 236558 849 586 5) (pin 236559 849 587 32)) (Cat (pin 236578 849 606 7) (pin 236585 849 613 6))) (Cat (Cat (pin 236584 849 612 1) (pin 236574 849 602 6)) (Cat (pin 236577 849 605 1) (pin 236575 849 603 5)))))).
Lemma connection : ExAluEnable.wired port.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma captured : ExMulDispatch.checked path.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extra_fields : ExAluIssue.valid path more.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma chosen : ExMulIssue.chosen (L 52760 651 525) (L 52756 509 440) fresh old.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem trace0 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let wb:=fst (snapshots (S (S j))) in
  let commit:=fst (snapshots (S k)) in let i:=Slots.slot (env (S k)) in
  let u:=word prev 16304 in let tag:=field u 158 7 in
  flag prev 52775=true -> field u 0 5=1 -> field u 114 3=ExAlu.code c ->
  field u 107 7=ExAlu.funct7 c -> field u 117 1=0 -> field u 118 1=0 ->
  field u 119 1=0 -> field u 126 1=1 ->
  flag st 56672=false -> flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  unique st tag lane0 -> retained env snapshots (S (S j)) k tag ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word prev 333944) (word prev 332044) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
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
  change (word prev 52760 = ExMulIssue.packet257 h (word prev 333944) (word prev 332044) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333944) (word prev 332044) u
    (proj1 (PhysicalPc.get _ _ H 333944 32 650 789 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 332044 32 650 807 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold st in Tag,X,Y,C,W,P,F,G,D,V. fold tag in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V. rewrite <- Tag in U,T. rewrite <- X,<- Y in O.
  exact (ExAluExecute0.trace0 _ _ _ _ _ c n L En N V Flush A B C F P W G
    ltac:(unfold flag;fold st;rewrite D;reflexivity) U T E O Z).
Qed.
End ExAluDispatch0.
