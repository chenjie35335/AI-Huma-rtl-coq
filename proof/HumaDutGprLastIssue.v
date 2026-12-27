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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge HumaDutEdgeRetire
 HumaDutReadLanes.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank
 HumaDutPrfPort HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.

From Huma Require Import HumaDutPc HumaDutArb HumaDutPrfWriter.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutWb.
From Huma Require Import HumaDutGprPermitPins HumaDutMatchRoutes HumaDutReclaim HumaDutArbKill
 HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.






From Huma Require Import HumaDutResultRd HumaDutLoadDecode.
From Huma Require Import HumaDutFetchLine HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutCsrEvent HumaDutRobMask.
From Huma Require Import HumaDutLdEnable HumaDutLdStep HumaDutArbIssue HumaDutArbKill.
From Huma Require Import HumaDutGprLastAlu HumaDutExAlu HumaDutStatusBits HumaDutExAluEnable
 HumaDutExAluIssue HumaDutExMulPermit HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask.
From Huma Require Import HumaDutExAluPath0 HumaDutExAluDispatch0.
From Huma Require Import HumaDutExAluPath1 HumaDutExAluDispatch1.
From Huma Require Import HumaDutExAluPath2 HumaDutExAluDispatch2.
From Huma Require Import HumaDutExAluPath3 HumaDutExAluDispatch3.
From Huma Require Import HumaDutExAluPath4 HumaDutExAluDispatch4.
From Huma Require Import HumaDutExAluPath5 HumaDutExAluDispatch5.
Module GprLastIssue.
Import StatusBits ExMulMask GprLastAlu.
Definition live prev st c a x y arg valid rs1 rs2 :=
  let u:=word prev arg in
  flag prev valid=true /\ field u 0 5=1 /\ field u 114 3=ExAlu.code c /\
  field u 107 7=ExAlu.funct7 c /\ field u 117 1=0 /\ field u 118 1=0 /\
  field u 119 1=0 /\ field u 126 1=1 /\ field u 158 7=a /\
  word prev rs1=x /\ word prev rs2=y /\ flag st 53563=false.
Inductive launch (prev st:State) (c:ExAlu.kind) (a x y:Z) : Z -> Z -> Prop :=
| lane0 : live prev st c a x y 16304 52775 333944 332044 -> flag st 56672=false ->
  launch prev st c a x y 53201 53437
| lane1 : live prev st c a x y 16463 52811 333931 331948 -> flag st 56811=false ->
  launch prev st c a x y 53210 53440
| lane2 : live prev st c a x y 16623 52847 333694 331898 -> flag st 56756=false ->
  launch prev st c a x y 53218 53444
| lane3 : live prev st c a x y 16780 52884 333607 331843 -> flag st 56890=false ->
  launch prev st c a x y 53226 53447
| lane4 : live prev st c a x y 16937 52905 333542 331762 ->
  launch prev st c a x y 53232 53451
| lane5 : live prev st c a x y 17093 52926 333493 331706 ->
  launch prev st c a x y 53237 53454.
Section Port0.
Import ExAluDispatch0.
Lemma drive0 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 16304 52775 333944 332044 -> flag st 56672=false ->
  field (word st 53201) 145 1=1 /\ field (word st 53201) 146 7=a /\ execution st c x y 53437.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush) N.
  set (u:=word prev 16304) in *.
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
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path0 _ _ J En N) as (_ & T & E & _).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit0 _ _ _ _ En N _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port0.
Section Port1.
Import ExAluDispatch1.
Lemma drive1 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 16463 52811 333931 331948 -> flag st 56811=false ->
  field (word st 53210) 145 1=1 /\ field (word st 53210) 146 7=a /\ execution st c x y 53440.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush) N.
  set (u:=word prev 16463) in *.
  destruct (ExAluEnable.pushed _ _ _ Edge connection (conj I Ty)) as [Fire Valid].
  destruct (ExMulPermit.no_flush _ _ J Flush) as [X0 X1].
  pose proof (ExAluEnable.enabled _ _ _ J connection Valid X0 X1) as En.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H chosen Fire) as S0.
  set (h:=data prev (match fresh with Cat q _ => q | q => q end)).
  change (word prev 52817 = ExMulIssue.packet257 h (word prev 333931) (word prev 331948) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333931) (word prev 331948) u
    (proj1 (PhysicalPc.get _ _ H 333931 32 650 790 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331948 32 650 808 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path1 _ _ J En N) as (_ & T & E & _).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit1 _ _ _ _ En N _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port1.
Section Port2.
Import ExAluDispatch2.
Lemma drive2 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 16623 52847 333694 331898 -> flag st 56756=false ->
  field (word st 53218) 145 1=1 /\ field (word st 53218) 146 7=a /\ execution st c x y 53444.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush) N.
  set (u:=word prev 16623) in *.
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
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path2 _ _ J En N) as (_ & T & E & _).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit2 _ _ _ _ En N _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port2.
Section Port3.
Import ExAluDispatch3.
Lemma drive3 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 16780 52884 333607 331843 -> flag st 56890=false ->
  field (word st 53226) 145 1=1 /\ field (word st 53226) 146 7=a /\ execution st c x y 53447.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush) N.
  set (u:=word prev 16780) in *.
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
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path3 _ _ J En N) as (_ & T & E & _).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit3 _ _ _ _ En N _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port3.
Section Port4.
Import ExAluDispatch4.
Lemma drive4 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 16937 52905 333542 331762 ->
  field (word st 53232) 145 1=1 /\ field (word st 53232) 146 7=a /\ execution st c x y 53451.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush).
  set (u:=word prev 16937) in *.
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
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path4 _ _ J En) as (_ & T & E).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit4 _ _ _ _ En _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port4.
Section Port5.
Import ExAluDispatch5.
Lemma drive5 d prev st e c a x y :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  live prev st c a x y 17093 52926 333493 331706 ->
  field (word st 53237) 145 1=1 /\ field (word st 53237) 146 7=a /\ execution st c x y 53454.
Proof.
  intros H J Edge (I & Ty & F3 & F7 & Iw & Imm & Pc & Den & Dest & A & B & Flush).
  set (u:=word prev 17093) in *.
  destruct (ExAluEnable.pushed _ _ _ Edge connection (conj I Ty)) as [Fire Valid].
  destruct (ExMulPermit.no_flush _ _ J Flush) as [X0 X1].
  pose proof (ExAluEnable.enabled _ _ _ J connection Valid X0 X1) as En.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H chosen Fire) as S0.
  set (h:=data prev (match fresh with Cat q _ => q | q => q end)).
  change (word prev 52932 = ExMulIssue.packet257 h (word prev 333493) (word prev 331706) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333493) (word prev 331706) u
    (proj1 (PhysicalPc.get _ _ H 333493 32 650 794 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331706 32 650 812 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold u in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V.
  destruct (path5 _ _ J En) as (_ & T & E).
  split;[exact (eq_trans E V)|]. split;[exact (eq_trans T (eq_trans Tag Dest))|].
  refine (unit5 _ _ _ _ En _ (eq_trans X A) (eq_trans Y B)).
  match type of D with word st ?v = 0 => assert (Zero:flag st v=false) by (unfold flag;rewrite D;reflexivity) end.
  exact (conj (conj C (conj F (conj P (conj W G)))) Zero).
Qed.
End Port5.
Lemma drive d prev st e c a x y pk o :
  observed d prev -> observed e st -> PrfEdge.timing prev st ->
  launch prev st c a x y pk o ->
  field (word st pk) 145 1=1 /\ field (word st pk) 146 7=a /\ execution st c x y o.
Proof.
  intros H J Edge L. destruct L.
  - now apply (drive0 d _ _ e _ _ _ _ H J Edge).
  - now apply (drive1 d _ _ e _ _ _ _ H J Edge).
  - now apply (drive2 d _ _ e _ _ _ _ H J Edge).
  - now apply (drive3 d _ _ e _ _ _ _ H J Edge).
  - now apply (drive4 d _ _ e _ _ _ _ H J Edge).
  - now apply (drive5 d _ _ e _ _ _ _ H J Edge).
Qed.
End GprLastIssue.
