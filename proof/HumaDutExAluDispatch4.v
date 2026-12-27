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
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath4 HumaDutExAluExecute4.
Module ExAluDispatch4.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire ExMulMask.
Definition port := ExAluEnable.Port (L 16937 470 689) (L 52905 508 16) (L 52906 473 169) (L 52907 510 392) (L 52909 320 76) (L 52910 511 621) (L 329558 513 690) (L 236905 849 933) (L 52893 100 113) (L 52894 106 1) (L 52895 295 45) (L 52897 110 383) (L 52898 296 101).
Definition path := ExMulDispatch.Path (L 52911 651 533) (L 52912 743 667) (L 329557 744 747) (L 236880 849 908) (L 236900 849 928) (L 236902 849 930) (L 236888 849 916) (L 236892 849 920).
Definition more := ExAluIssue.Extra (L 236894 849 922) (L 236889 849 917) (L 236901 849 929) (L 236899 849 927) (L 236879 849 907).
Definition fresh := (Cat (Cat (Cat (pin 129565 486 158 32) (pin 129591 482 603 1)) (Cat (pin 129618 482 604 1) (pin 129657 481 722 32))) (Cat (Cat (Cat (sub 16937 470 689 165 158 7) (pin 333542 650 793 32)) (Cat (pin 331762 650 811 32) (Lit 3 0))) (Cat (Cat (sub 16937 470 689 165 131 6) (sub 16937 470 689 165 125 3)) (Cat (sub 16937 470 689 165 38 82) (sub 16937 470 689 165 0 26))))).
Definition old := (Cat (Cat (Cat (Cat (pin 236895 849 923 32) (pin 236887 849 915 1)) (Cat (pin 236885 849 913 1) (pin 236886 849 914 32))) (Cat (Cat (Cat (pin 236880 849 908 7) (pin 236900 849 928 32)) (Cat (pin 236902 849 930 32) (pin 236881 849 909 1))) (Cat (Cat (pin 236882 849 910 1) (pin 236883 849 911 1)) (Cat (pin 236884 849 912 6) (pin 236891 849 919 1))))) (Cat (Cat (Cat (Cat (pin 236879 849 907 1) (pin 236898 849 926 1)) (Cat (pin 236899 849 927 1) (pin 236901 849 929 1))) (Cat (Cat (pin 236892 849 920 1) (pin 236888 849 916 3)) (Cat (pin 236889 849 917 7) (pin 236890 849 918 32)))) (Cat (Cat (Cat (pin 236877 849 905 5) (pin 236878 849 906 32)) (Cat (pin 236897 849 925 7) (pin 236904 849 932 6))) (Cat (Cat (pin 236903 849 931 1) (pin 236893 849 921 6)) (Cat (pin 236896 849 924 1) (pin 236894 849 922 5)))))).
Lemma connection : ExAluEnable.wired port.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma captured : ExMulDispatch.checked path.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extra_fields : ExAluIssue.valid path more.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma chosen : ExMulIssue.chosen (L 52911 651 533) (L 52907 510 392) fresh old.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem trace4 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let wb:=fst (snapshots (S (S j))) in
  let commit:=fst (snapshots (S k)) in let i:=Slots.slot (env (S k)) in
  let u:=word prev 16937 in let tag:=field u 158 7 in
  flag prev 52905=true -> field u 0 5=1 -> field u 114 3=ExAlu.code c ->
  field u 107 7=ExAlu.funct7 c -> field u 117 1=0 -> field u 118 1=0 ->
  field u 119 1=0 -> field u 126 1=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  unique st tag lane4 -> retained env snapshots (S (S j)) k tag ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word prev 333542) (word prev 331762) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L R prev st wb commit i u tag I Ty F3 F7 Iw Imm Pc Den Flush A B U T E O Z.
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
  change (word prev 52911 = ExMulIssue.packet257 h (word prev 333542) (word prev 331762) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333542) (word prev 331762) u
    (proj1 (PhysicalPc.get _ _ H 333542 32 650 793 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331762 32 650 811 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold st in Tag,X,Y,C,W,P,F,G,D,V. fold tag in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V. rewrite <- Tag in U,T. rewrite <- X,<- Y in O.
  exact (ExAluExecute4.trace4 _ _ _ _ _ c n L En V Flush A B C F P W G
    ltac:(unfold flag;fold st;rewrite D;reflexivity) U T E O Z).
Qed.
End ExAluDispatch4.
