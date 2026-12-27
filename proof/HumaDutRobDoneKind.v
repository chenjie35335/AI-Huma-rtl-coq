From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneBankMap HumaDutRobDoneBank HumaDutRobDoneAllocation
 HumaDutRobDoneDispatch HumaDutRobDoneEnqueue HumaDutRobDonePort HumaDutStq HumaDutMatchDispatch
 HumaDutMatchMux HumaDutSqNextDispatch.
Module RobKind.
Import RobBankMap.
Definition lane i := nth i MatchDispatch.dispatch MatchDispatch.lane0.
Fixpoint encoded st b n :=
  match n with
  | O => None
  | S i => if flag st (Stq.id (select (link b i))) then Some (lane i) else encoded st b i
  end.
Lemma wiring st b : (b<8)%nat ->
  MatchMux.chosen st (SqNextDispatch.bank b) = encoded st b 8.
Proof. intro B. do 8 (destruct b;[reflexivity|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma gate b i : (b<8)%nat -> (i<8)%nat ->
  flag st (Stq.id (select (link b i)))=RobBank.hit st b i.
Proof.
  intros J I.
  pose proof (RobPort.each_apply _ _ (proj1 (proj1 (andb_true_iff _ _)
    (RobPort.each_apply _ _ checked b J))) i I) as R.
  unfold audit in R. cbv zeta in R. rewrite !andb_true_iff in R.
  destruct R as [[[A D] W] L].
  destruct (RobBank.addr d st H i I) as [U V].
  pose proof (RobBank.equal d st H _ _ _ _ _ A U ltac:(lia)) as C.
  exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _
    (RobBank.certified _ _ _ D) (RobBank.pulse_value d st H i I) C)).
Qed.
Lemma decode b n : (b<8)%nat -> (n<=8)%nat ->
  encoded st b n=option_map lane (RobBank.choice st b n).
Proof.
  intros B N. induction n; [reflexivity|]. cbn [encoded RobBank.choice].
  rewrite (gate b n B ltac:(lia)),IHn by lia. destruct (RobBank.hit _ _ _);reflexivity.
Qed.
Lemma route b i : (b<8)%nat -> RobEnqueue.active st i ->
  RobDispatch.index st i mod 8=Z.of_nat b ->
  MatchMux.chosen st (SqNextDispatch.bank b)=Some (lane i).
Proof.
  intros B [I T] M. rewrite (wiring _ _ B),(decode b 8 B ltac:(lia)).
  assert (X:RobBank.choice st b 8=Some i).
  { apply (proj2 (RobAllocation.choice_hit d st H b 8 i ltac:(lia))).
    split; [exact I|]. apply RobAllocation.match_lane. exact (conj T M). }
  rewrite X. reflexivity.
Qed.
Theorem packet b i : (b<8)%nat -> RobEnqueue.active st i ->
  RobDispatch.index st i mod 8=Z.of_nat b ->
  SqNextDispatch.packet_kind st b=pick st 5 (MatchDispatch.f21 (lane i)).
Proof.
  intros B A R. unfold SqNextDispatch.packet_kind. rewrite (route b i B A R). reflexivity.
Qed.
End Circuit.
End RobKind.
