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
Module ExAluDispatch3.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire ExMulMask.
Definition port := ExAluEnable.Port (L 16780 454 354) (L 52884 507 348) (L 52885 456 356) (L 52886 510 79) (L 52888 343 11) (L 52889 511 588) (L 329564 513 657) (L 236876 849 904) (L 52871 100 112) (L 52872 106 0) (L 52873 295 44) (L 52876 110 382) (L 52877 296 100).
Definition path := ExMulDispatch.Path (L 52890 651 532) (L 52891 743 666) (L 329563 744 746) (L 236851 849 879) (L 236871 849 899) (L 236873 849 901) (L 236859 849 887) (L 236863 849 891).
Definition more := ExAluIssue.Extra (L 236865 849 893) (L 236860 849 888) (L 236872 849 900) (L 236870 849 898) (L 236850 849 878).
Definition fresh := (Cat (Cat (Cat (pin 129476 473 262 32) (pin 129495 466 682 1)) (Cat (pin 129521 466 683 1) (pin 129535 465 33 32))) (Cat (Cat (Cat (sub 16780 454 354 165 158 7) (pin 333607 650 792 32)) (Cat (pin 331843 650 810 32) (Lit 3 0))) (Cat (Cat (sub 16780 454 354 165 131 6) (sub 16780 454 354 165 125 3)) (Cat (sub 16780 454 354 165 38 82) (sub 16780 454 354 165 0 26))))).
Definition old := (Cat (Cat (Cat (Cat (pin 236866 849 894 32) (pin 236858 849 886 1)) (Cat (pin 236856 849 884 1) (pin 236857 849 885 32))) (Cat (Cat (Cat (pin 236851 849 879 7) (pin 236871 849 899 32)) (Cat (pin 236873 849 901 32) (pin 236852 849 880 1))) (Cat (Cat (pin 236853 849 881 1) (pin 236854 849 882 1)) (Cat (pin 236855 849 883 6) (pin 236862 849 890 1))))) (Cat (Cat (Cat (Cat (pin 236850 849 878 1) (pin 236869 849 897 1)) (Cat (pin 236870 849 898 1) (pin 236872 849 900 1))) (Cat (Cat (pin 236863 849 891 1) (pin 236859 849 887 3)) (Cat (pin 236860 849 888 7) (pin 236861 849 889 32)))) (Cat (Cat (Cat (pin 236848 849 876 5) (pin 236849 849 877 32)) (Cat (pin 236868 849 896 7) (pin 236875 849 903 6))) (Cat (Cat (pin 236874 849 902 1) (pin 236864 849 892 6)) (Cat (pin 236867 849 895 1) (pin 236865 849 893 5)))))).
Lemma connection : ExAluEnable.wired port.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma captured : ExMulDispatch.checked path.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extra_fields : ExAluIssue.valid path more.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma chosen : ExMulIssue.chosen (L 52890 651 532) (L 52886 510 79) fresh old.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem trace3 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let wb:=fst (snapshots (S (S j))) in
  let commit:=fst (snapshots (S k)) in let i:=Slots.slot (env (S k)) in
  let u:=word prev 16780 in let tag:=field u 158 7 in
  flag prev 52884=true -> field u 0 5=1 -> field u 114 3=ExAlu.code c ->
  field u 107 7=ExAlu.funct7 c -> field u 117 1=0 -> field u 118 1=0 ->
  field u 119 1=0 -> field u 126 1=1 ->
  flag st 56890=false -> flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  unique st tag lane3 -> retained env snapshots (S (S j)) k tag ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word prev 333607) (word prev 331843) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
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
  change (word prev 52890 = ExMulIssue.packet257 h (word prev 333607) (word prev 331843) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333607) (word prev 331843) u
    (proj1 (PhysicalPc.get _ _ H 333607 32 650 792 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331843 32 650 810 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold st in Tag,X,Y,C,W,P,F,G,D,V. fold tag in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V. rewrite <- Tag in U,T. rewrite <- X,<- Y in O.
  exact (ExAluExecute3.trace3 _ _ _ _ _ c n L En N V Flush A B C F P W G
    ltac:(unfold flag;fold st;rewrite D;reflexivity) U T E O Z).
Qed.
End ExAluDispatch3.
