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
From Huma Require Import HumaDutSqNextCert.
Module NpcDeepIqTagCert.
Import WbRobMask WbRobRest WbRobRetained.
Inductive field := Group | Slot.
Definition width a := match a with Group => 6 | Slot => 3 end.
Definition off a := match a with Group => 79 | Slot => 76 end.
Definition delta a := match a with Group => 9 | Slot => 11 end.
Definition src a := match a with Group => 118 | Slot => 115 end.
Definition key n a := SqNextEntries.start (n mod 8) (n/8) + delta a.
Definition pin n a :=
 let k:=key n a in
 if k <? 257568 then L k 863 (Z.to_nat (k-256082))
 else if k <? 259059 then L k 864 (Z.to_nat (k-257568))
 else L k 865 (Z.to_nat (k-259059)).
Definition fragment t a := ReadZero.t (gated t) 146 (off a).
Definition connections (f:lookup_fn) n t a :=
  let l:=pin n a in let w:=width a in
  ArbBus.field (packed t) (off a) w = Some (Some (tapped l w)) /\
  f (ReadZero.page l) (idx l) = Some (RV.Eqn (id l) w true None
    (RV.resize w (tap_expr w (fragment t a)))).
Fixpoint rows f n ts :=
  match ts with [] => True | t::us => (connections f n t Group /\ connections f n t Slot) /\ rows f (S n) us end.
Local Notation memo := (cache [863;864;865]%nat).
Definition check (f:lookup_fn) n t a :=
 let l:=pin n a in let w:=width a in
 match ArbBus.field (packed t) (off a) w, f (ReadZero.page l) (idx l) with
 | Some (Some (Tap k u None p i)), Some (RV.Eqn j v true None x) =>
 (k=?id l) && (u=?w) && Nat.eqb p (ReadZero.page l) && Nat.eqb i (idx l) &&
 (j=?id l) && (v=?w) && SqNextCert.same x (RV.resize w (tap_expr w (fragment t a)))
 | _,_=>false end.
Lemma checked_one f n t a:check f n t a=true -> connections f n t a.
Proof.
 unfold check,connections. destruct (ArbBus.field _ _ _) as [[[k u [h|] p i]|]|];try discriminate.
 destruct (f _ _) as [[j v [] [b|] x]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,!Nat.eqb_eq.
 intros [[[[[[-> ->] ->] ->] ->] ->] X]. rewrite (SqNextCert.sound _ _ X). split;reflexivity.
Qed.
Fixpoint checks f n ts:=
 match ts with []=>true |t::us=>check f n t Group && check f n t Slot && checks f (S n) us end.
Lemma checked_rows f n ts:checks f n ts=true -> rows f n ts.
Proof.
 revert n. induction ts as [|t ts IH];intro n;cbn [checks rows];[auto|].
 rewrite !andb_true_iff. intros [[A B] C]. exact (conj (conj (checked_one _ _ _ _ A)
   (checked_one _ _ _ _ B)) (IH _ C)).
Qed.
Lemma checked : rows memo O WbRobEdge.tails.
Proof. apply checked_rows. vm_compute;reflexivity. Qed.
Lemma at_n n xs i r a :
  rows memo n xs -> nth_error xs i = Some r -> connections (row_at cells) (n+i) r a.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r.
    destruct A as [[A B] _]. assert (C : connections memo n r a) by (destruct a;assumption).
    destruct C as [P Q]. split;[exact P|]. rewrite cache_ok in Q. exact Q.
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Lemma pin_id n a : id (pin n a) = key n a.
Proof. unfold pin. repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity. Qed.
End NpcDeepIqTagCert.
