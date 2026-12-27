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
From Huma Require Import HumaDutResult HumaDutWbBase HumaDutWbSelect.
Import Result.
Module Graph.
(* The result path changes width once. Each row follows the same instruction
   selectors, but writes its own 32-bit value on a destination match. *)
Inductive action :=
| Hold
| Promote (child:nat)
| Write (value:datum) (older:nat)
| Branch (sel:pin) (yes no:nat).
Record step := Step { width:Z; address:pin; data:pin; cmd:action }.
Record lane := Lane { out:pin; aux:pin }.
Definition blank := P 0 0 0.
Definition left s := match cmd s with Hold => RV.lit 5 0 | _ => refpin (address s) end.
Definition right s := match cmd s with
  | Hold => RV.lit (width s) 0
  | Promote _ => pad 63 32 (refpin (data s))
  | _ => refpin (data s) end.
Definition bank_expr l := refpin (out l).
Definition get n xs := nth n xs (Step 0 blank blank Hold).
Definition atlane n ls := nth n ls (Lane blank blank).
Definition oneOf w := w=32 \/ w=63.
Definition common xs s :=
  let w := width s in oneOf w /\
  match cmd s with
  | Hold => True
  | Promote n =>
    let a := get n xs in
    (n < List.length xs)%nat /\ width a = 32 /\ w = 63 /\
    left s = left a /\ right a = refpin (data s)
  | Write v n =>
    (n < List.length xs)%nat /\ width (get n xs) = w /\
    valid v /\ id (address s) = 225341 /\
    drives (data s) w (VExprCond (node 98359) (resultExpr w v) (right (get n xs)))
  | Branch g m n =>
    let a := get m xs in let b := get n xs in
    (m < List.length xs)%nat /\ (n < List.length xs)%nat /\
    width a = w /\ width b = w /\ atw g 1 /\
    drives (address s) 5 (choose g (left a) (left b)) /\
    drives (data s) w (choose g (right a) (right b))
  end.
Definition wiring gate ls s l :=
  match cmd s with
  | Hold => atw (out l) 32
  | Promote n => bank_expr l = bank_expr (atlane n ls)
  | Write v n =>
    let old := bank_expr (atlane n ls) in
    drives (aux l) 32 (choose gate (lowExpr v) old) /\
    drives (out l) 32 (VExprCond (node 98359) (refpin (aux l)) old)
  | Branch g m n =>
    drives (out l) 32 (choose g (bank_expr (atlane m ls)) (bank_expr (atlane n ls)))
  end.
Fixpoint shared xs :=
  match xs with [] => True | s::ss => common ss s /\ shared ss end.
Fixpoint connected gate xs ls :=
  match xs,ls with
  | [],[] => True
  | s::ss,l::ll => wiring gate ll s l /\ connected gate ss ll
  | _,_ => False end.
Definition selected i gate :=
  drives gate 1 (test (RV.lit 5 i) (node 225341)).
Definition terminal s := width s = 63 /\ left s = node 100712 /\ right s = node 99998.
Definition verified i gate xs ls :=
  selected i gate /\ connected gate xs ls /\ bank_expr (atlane 0 ls) = node (WbSelect.next_id i).
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma matching i gate : 0<i<32 -> selected i gate ->
   B (id gate) (i =? word st 225341).
Proof.
  intros I T. pose proof (pin_ok d st H (P 225341 406 658) 5 ltac:(lia) ltac:(vm_compute;auto)) as [A V].
  change (0 <= word st 225341 < 2^5) in A.
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast,test in *. cbn [evalExpr sfbits].
  change (ev d st (node 225341) = value 5 (word st 225341)) in V.
  unfold ev,node in *. cbn [evalExpr] in V |- *. rewrite V.
  change (value 1 (Z.land ((Z.b2z ((i mod 2^5) =? ((word st 225341) mod 2^5)) mod 2) mod 2) 1) =
    value 1 (Z.b2z (i =? word st 225341))).
  rewrite (Z.mod_small _ _ A),(Z.mod_small i (2^5) ltac:(lia)). destruct (i =? word st 225341);reflexivity.
Qed.
Lemma nonzero : B 98359 (negb (word st 225341 =? 0)).
Proof.
  pose proof (pin_ok d st H (P 225341 406 658) 5 ltac:(lia) ltac:(vm_compute;auto)) as [A V].
  change (0 <= word st 225341 < 32) in A.
  change (rd d st 225341 = value 5 (word st 225341)) in V.
  apply (compute _ _ H 98359 1 413 39 (VExprUniOp VUniOr (node 225341)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in V. rewrite V.
  replace (word st 225341) with (Z.of_nat (Z.to_nat (word st 225341))) by lia.
  assert (Y : (Z.to_nat (word st 225341%Z) < 32)%nat) by lia.
  revert Y; generalize (Z.to_nat (word st 225341));intro j;
    do 32 (destruct j; [intros;reflexivity|]);lia.
Qed.
Variable i : Z.
Variable gate : pin.
Hypothesis I : 0<i<32.
Hypothesis T : selected i gate.
Definition related s l := exists a b c,
  G 5 (left s) a /\ G (width s) (right s) b /\ G 32 (bank_expr l) c /\
  (a = i -> c = b mod 2^32).
Definition invariant xs ls :=
  forall n, (n < List.length xs)%nat -> related (get n xs) (atlane n ls).
Lemma advance xs ls s l : common xs s -> wiring gate ls s l ->
  invariant xs ls -> related s l.
Proof.
  destruct s as [w p q [|n|v n|g m n]]; cbn [common cmd width address data wiring];
    intros [W S] L F; unfold oneOf in W;cbn [cmd width address data] in W,S.
  - exists 0,0,(word st (id (out l))).
    refine (conj (zero d st 5 ltac:(lia)) (conj (zero d st w ltac:(lia))
      (conj (pin_ok _ _ H _ 32 ltac:(lia) L) _))). lia.
  - destruct S as [N [D [-> [U V]]]]. destruct (F _ N) as (a & b & c & A & B0 & C & R).
    rewrite D,V in B0. exists a,b,c. rewrite <- L in C. rewrite <- U in A.
    exact (conj A (conj (widen _ _ 63 32 _ _ ltac:(lia) ltac:(lia) B0) (conj C R))).
  - destruct S as (N & D & Q & P0 & M). destruct L as [X Y].
    destruct (F _ N) as (a & b & c & A & B0 & C & R). rewrite D in B0.
    destruct (correct _ _ H v w Q W) as [x [X1 X2]].
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) nonzero X1 B0) as E.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ X ltac:(lia) (matching _ _ I T) X2 C) as J.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia) nonzero J C) as K.
    pose proof (pin_ok d st H (P 225341 406 658) 5 ltac:(lia) ltac:(vm_compute;auto)) as Z.
    assert (U : G 5 (refpin p) (word st 225341)) by (unfold refpin;rewrite P0;exact Z).
    unfold related. cbn [width left right cmd address data].
    refine (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj U (conj E (conj K _)))))).
    intro Eq. rewrite Eq, Z.eqb_refl, (proj2 (Z.eqb_neq i 0) ltac:(lia)). reflexivity.
  - destruct S as (M & N & D & U & A & X & Y).
    destruct (F _ M) as (a & b & c & P1 & Q1 & C1 & R1).
    destruct (F _ N) as (e & f & h & P2 & Q2 & C2 & R2).
    rewrite D in Q1. rewrite U in Q2.
    pose proof (tap_bit _ _ H _ _ _ A) as Bit.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ X ltac:(lia) Bit P1 P2) as E.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia) Bit Q1 Q2) as J.
    pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) Bit C1 C2) as K.
    unfold related. cbn [width left right cmd address data].
    refine (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj E (conj J (conj K _)))))).
    destruct (flag st (id g));assumption.
Qed.
Lemma induction_graph xs ls : shared xs -> connected gate xs ls -> invariant xs ls.
Proof.
  revert ls. induction xs as [|s xs IH]; intros ls S L n N;[inversion N|].
  destruct ls as [|l ls]; [contradiction|]. destruct S as [P Q]. destruct L as [X Y].
  pose proof (IH ls Q Y) as F.
  destruct n; [exact (advance _ _ _ _ P X F)|apply (F n);cbn in N;lia].
Qed.
Theorem bank xs ls : shared xs -> terminal (get 0 xs) -> verified i gate xs ls ->
  forall y, DutTrace.signal st 100712 5 i -> DutTrace.signal st 99998 63 y ->
  DutTrace.signal st (WbSelect.next_id i) 32 (y mod 2^32).
Proof.
  intros S [W [A B0]] [_ [C D]] y [_ X] [_ Y].
  assert (N : (0 < List.length xs)%nat) by (destruct xs;[discriminate|cbn;lia]).
  destruct (induction_graph _ _ S C 0%nat N) as (a & b & c & P0 & Q & R & E).
  rewrite W,B0 in Q. rewrite A in P0. rewrite D in R.
  pose proof (HumaDutWbBase.WbBase.observed_pin _ _ _ _ _ (proj2 P0)) as J.
  pose proof (HumaDutWbBase.WbBase.observed_pin _ _ _ _ _ (proj2 Q)) as K.
  rewrite X in J. rewrite Y in K. injection J as X0. injection K as Y0.
  subst a b. rewrite <- (E eq_refl). exact (conj (proj1 R)
    (HumaDutWbBase.WbBase.observed_pin _ _ _ _ _ (proj2 R))).
Qed.
End Run.
End Graph.
