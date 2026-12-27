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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutResultCheck.
Module CsrPathMarkerCert.
Import WbRobMask WbRobRest WbRobRetained.
Definition key n:=SqNextEntries.start (n mod 8) (n/8)+16.
Definition located_tag n :=
  let k:=SqNextEntries.start (n mod 8) (n/8)+16 in
  if k <? 257568 then L k 863 (Z.to_nat (k-256082))
  else if k <? 259059 then L k 864 (Z.to_nat (k-257568))
  else L k 865 (Z.to_nat (k-259059)).
Definition tag_slice t := ReadZero.t (gated t) 146 87.
Definition connections (f:lookup_fn) n t :=
  let l:=located_tag n in
  ArbBus.field (packed t) 87 1 = Some (Some (tapped l 1)) /\
  f (ReadZero.page l) (idx l) = Some (RV.Eqn (id l) 1 true None
    (RV.resize 1 (tap_expr 1 (tag_slice t)))).
Fixpoint rows f n ts :=
  match ts with [] => True | t::us => connections f n t /\ rows f (S n) us end.
Local Notation memo := (cache [863;864;865]%nat).
Lemma append n xs ys :
  rows memo n xs -> rows memo (n+List.length xs) ys -> rows memo n (xs ++ ys)%list.
Proof.
  revert n. induction xs as [|x xs IH];intros n A B.
  - rewrite Nat.add_0_r in B. exact B.
  - cbn [List.length] in B. rewrite Nat.add_succ_r in B. destruct A as [C D].
    exact (conj C (IH (S n) D B)).
Qed.
Local Definition connection_b (f:lookup_fn) n t :=
  let l:=located_tag n in
  match ArbBus.field (packed t) 87 1 with
  | Some (Some (Tap k u None p i)) =>
    (k =? id l) && (u =? 1) && Nat.eqb p (ReadZero.page l) && Nat.eqb i (idx l)
  | _=>false end &&
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j w true None e) =>
    (j =? id l) && (w =? 1) && ResultCheck.same e (RV.resize 1 (tap_expr 1 (tag_slice t)))
  | _=>false end.
Local Lemma connection_ok f n t : connection_b f n t=true -> connections f n t.
Proof.
  unfold connection_b,connections. cbv zeta. intro C. apply andb_prop in C as [A B]. split.
  - destruct (ArbBus.field _ _ _) as [[[k u [x|] p i]|]|];try discriminate.
    rewrite !andb_true_iff,!Nat.eqb_eq,!Z.eqb_eq in A.
    destruct A as [[[-> ->] ->] ->]. reflexivity.
  - destruct (f _ _) as [[j w [] [x|] e]|];try discriminate.
    rewrite !andb_true_iff,!Z.eqb_eq in B. destruct B as [[-> ->] E].
    now rewrite (ResultCheck.sound _ _ E).
Qed.
Local Fixpoint check_rows f n ts :=
 match ts with []=>true | t::us=>connection_b f n t && check_rows f (S n) us end.
Local Lemma checks f n ts : check_rows f n ts=true -> rows f n ts.
Proof.
 revert n. induction ts as [|x xs IH];intros n H;[exact I|].
 cbn [check_rows] in H. apply andb_prop in H as [A B].
 exact (conj (connection_ok _ _ _ A) (IH _ B)).
Qed.
Lemma checked : rows memo O WbRobEdge.tails.
Proof.
  assert (E:(let f:=memo in check_rows f O WbRobEdge.tails)=true) by (vm_compute;reflexivity).
  exact (checks _ _ _ E).
Qed.
Lemma at_n n xs i r :
  rows memo n xs -> nth_error xs i = Some r -> connections (row_at cells) (n+i) r.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r. destruct A as [[P Q] _].
    split; [exact P|]. rewrite cache_ok in Q. exact Q.
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Lemma tag_id n : id (located_tag n) = SqNextEntries.start (n mod 8) (n/8)+16.
Proof. unfold located_tag. repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity. Qed.
End CsrPathMarkerCert.
