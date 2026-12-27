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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluCore HumaDutExAluAdd.
Module ExAluSelect.
Import ExAlu ExAluTree ExAluLogic.
Definition control_word c :=
  match c with ADD => 0 | SUB => 2^35 | AND => 2^30 | OR => 2^29 | XOR => 2^28 end.
Definition bitval x i := bitSlice x i (i+1) =? 1.
Fixpoint reduce x h n :=
  match n with O => bitval x h | S a => reduce x (h+1) a || bitval x h end.
Fixpoint chain ctl h (ps:list link) (t:tap) :=
  match ps with
  | [] => t=ct ctl h /\ proper 1 t
  | k::tl =>
    let prev:=match tl with [] => ct ctl (h+1) | a::_ => plain a 1 end in
    t=plain k 1 /\ proper 1 (ct ctl h) /\
    drives k 1 (VExprBinOp VBinBOr (tap_expr 1 prev) (test ctl h)) /\
    chain ctl (h+1) tl prev
  end.
Record wiring := Wiring { compare_path:list link; logic_path:list link;
   pack_path:list link; unary_path:list link; clmul_path:list link }.
Definition ok ctl h n ps t := List.length ps = n /\ chain ctl h ps t.
Definition wired m u a w :=
  let ctl := ctrl u in control m=ctl /\ enable (adder m)=plain a 1 /\
  ok ctl 31 1%nat (compare_path w) (enable (compare m)) /\
  ok ctl 28 2%nat (logic_path w) (enable (logical_arm m)) /\
  match map enable (others m) with
  | [mm;sh;be;pk;un;cl] =>
    mm=ct ctl 25 /\ sh=ct ctl 22 /\ be=ct ctl 18 /\
    ok ctl 16 1%nat (pack_path w) pk /\ ok ctl 9 6%nat (unary_path w) un /\
    ok ctl 6 2%nat (clmul_path w) cl
  | _ => False end.
Definition decode st u a c :=
  flag st (id (sel (pa u)))=false /\ flag st (id (sel (pb u)))=false /\
  flag st (id a)=arithmetic c /\ word st (id (ctrl u))=control_word c.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma reduce_chain ctl h ps t : chain ctl h ps t ->
  ev d st (tap_expr 1 t) = value 1 (Z.b2z (reduce (word st (id ctl)) h (List.length ps))).
Proof.
  revert h t. induction ps as [|k tl IH];intros h t C.
  - destruct C as [-> T]. exact (bit_value _ _ H _ _ T eq_refl).
  - cbn [chain] in C. destruct C as [-> [T [M P]]].
    pose proof (IH _ _ P) as X. pose proof (bit_value _ _ H _ _ T eq_refl) as Y.
    change (signal st (ct ctl h)) with (bitval (word st (id ctl)) h) in Y.
    apply (Frame.compute _ _ H _ _ _ _ _ _ M).
    unfold ev,RV.resize,RV.cast,test. cbn [evalExpr]. fold (ev d st).
    rewrite X,Y. cbn [List.length reduce].
    destruct (reduce _ _ _),(bitval _ _);reflexivity.
Qed.
Lemma derived ctl h n ps t : ok ctl h n ps t ->
  signal st t = reduce (word st (id ctl)) h n.
Proof.
  intros [<- C]. pose proof (reduce_chain _ _ _ _ C) as P.
  destruct ps as [|k tl].
  - destruct C as [-> _]. reflexivity.
  - cbn [chain] in C. destruct C as [-> _]. exact (ReadRoute.bit_value _ _ _ _ P).
Qed.
Lemma selected_bits m u a w c : wired m u a w -> decode st u a c ->
  ExAluTree.selected st m (arithmetic c).
Proof.
  intros (D & A & B & C & T) (_ & _ & Y & X).
  pose proof (derived _ _ _ _ _ B) as P. pose proof (derived _ _ _ _ _ C) as Q.
  unfold ExAluTree.selected,triggered,wordsel. rewrite A,P,Q,D.
  split;[exact Y|]. rewrite X.
  split;[destruct c;reflexivity|]. split;[destruct c;reflexivity|].
  split.
  - change (Forall (fun e => signal st (enable e)=false) (others m)).
    rewrite <- (Forall_map enable (fun t => signal st t=false)).
    destruct (map enable (others m)) as [|mm [|sh [|be [|pk [|un [|cl [|q tl]]]]]]];try contradiction.
    destruct T as (-> & -> & -> & E & F & G).
    pose proof (derived _ _ _ _ _ E) as J. pose proof (derived _ _ _ _ _ F) as K.
    pose proof (derived _ _ _ _ _ G) as L. rewrite X in J,K,L.
    repeat constructor;try (rewrite J || rewrite K || rewrite L); try (destruct c;reflexivity).
    all: unfold signal,pick,ct,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
  - unfold signal,pick,ReadZero.t;cbn [offset key];rewrite X;destruct c;reflexivity.
Qed.
Theorem controls m u a w c : wired m u a w -> decode st u a c -> ExAluCore.controls st m u c.
Proof.
  intros K D. split;[exact (selected_bits _ _ _ _ _ K D)|].
  destruct D as (P & Q & _ & X). destruct c;
    cbv beta iota zeta delta [arithmetic ExAluAdd.selected ExAluLogic.selected];
    unfold ctlbit,signal,pick,ExAluAdd.amount,ct,ReadZero.t;
    cbn [offset key];rewrite X;repeat split;auto.
Qed.
End Run.
End ExAluSelect.
