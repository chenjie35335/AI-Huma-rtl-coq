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
Module CsrRoute.

(* Every nonterminal lane observes the bank before the edge.  On a
   terminal lane each bank field is taken from the post-edge snapshot. *)
Record field := Field { pre : Z; post : Z; spec : Z; bus : column }.
Definition flags := [node 200688; node 201536; node 202385; node 203084;
                     node 203910; node 204827; node 205690; RV.lit 1 1].
Definition gate i := nth i flags (RV.lit 1 1).
Definition terminal st i :=
  if (i <? 7)%nat then bitSlice (word st 232806) (Z.of_nat i+1) (Z.of_nat i+2) =? 0
  else true.
Definition sampled st i c := if terminal st i then word st (post c) else word st (pre c).
Definition wired c (t : tap) (g : RV.expr) :=
  offset t = None /\
  row_at cells (page t) (index t) = Some (assignment (key t) (width (bus c))
    (VExprCond g (node (post c)) (node (pre c)))).
Fixpoint linked c xs ys :=
  match xs,ys with
  | [],[] => True
  | t::ts,g::gs => wired c t g /\ linked c ts gs
  | _,_ => False end.
Lemma linked_all c xs ys : linked c xs ys -> Forall2 (wired c) xs ys.
Proof.
  revert ys. induction xs; intros [|y ys] S; try contradiction; constructor.
  - exact (proj1 S).
  - apply IHxs. exact (proj2 S).
Qed.
Definition binding j c :=
  match pin_pair j with
  | Some (_,_,_,_,_,VExprBinOp VBinEq (VExprId a) (VExprId b)) =>
      a = out_id (bus c) /\ b = spec c
  | _ => False end.
Definition wiring j c :=
  certified (bus c) /\ binding j c /\ Forall2 (wired c) (sources (bus c)) flags /\
  (exists p n, located p n (pre c) (width (bus c))) /\
  (exists p n, located p n (post c) (width (bus c))) /\
  (exists p n, located p n (spec c) (width (bus c))).

Section Route.
Variables d st : State.
Hypothesis H : observed d st.
Lemma read_word k w : (exists p n, located p n k w) ->
  0 <= word st k < 2^w /\ rd d st k = value w (word st k).
Proof.
  intros (p & n & T). destruct (typed _ _ H _ _ _ _ T) as [R [x [B X]]].
  unfold word. rewrite R,X. exact (conj B eq_refl).
Qed.
Lemma detect a p n off :
  1 <= off <= 7 ->
  row_at cells p n = Some (assignment a 1 (VExprUniOp VUniNot
    (tap_expr 1 (Tap 232806 8 (Some off) 846%nat 840%nat)))) ->
  ev d st (node a) = value 1 (Z.b2z (bitSlice (word st 232806) off (off+1) =? 0)).
Proof.
  intros L T. pose proof (good_tap _ _ H 1 (Tap 232806 8 (Some off) 846%nat 840%nat)
    ltac:(lia) ltac:(split;[vm_compute;split;reflexivity|cbn;lia])) as [B S].
  cbn [pick offset key] in B,S.
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite S.
  remember (bitSlice _ _ _) as x. change (0 <= x < 2) in B.
  assert (x=0 \/ x=1) as [-> | ->] by lia; reflexivity.
Qed.
Lemma last_lane i : (i < 8)%nat ->
  ev d st (gate i) = value 1 (Z.b2z (terminal st i)).
Proof.
  intro L. unfold terminal.
  replace (Z.of_nat i+2) with (Z.of_nat i+1+1) by lia.
  destruct i; [apply (detect 200688 13%nat 123%nat 1 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 201536 13%nat 124%nat 2 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 202385 13%nat 125%nat 3 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 203084 13%nat 126%nat 4 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 203910 13%nat 127%nat 5 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 204827 13%nat 128%nat 6 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [apply (detect 205690 13%nat 129%nat 7 ltac:(lia) ltac:(vm_compute;reflexivity))|].
  destruct i; [reflexivity|lia].
Qed.
Lemma indexed c xs ys i :
  Forall2 (wired c) xs ys -> (i < List.length xs)%nat ->
  exists t, nth_error xs i = Some t /\ wired c t (nth i ys (RV.lit 1 1)).
Proof.
  intros W. revert i. induction W as [|t g ts gs W _ IH]; intros [|i] L;
    cbn in L; try lia.
  - exists t. now split.
  - apply IH. lia.
Qed.
Lemma bank_value i j c :
  wiring j c -> (i < 8)%nat -> selected st i (bus c) ->
  rd d st (out_id (bus c)) = value (width (bus c)) (sampled st i c).
Proof.
  intros (C & _ & W & P & Q & _) I V.
  destruct C as (B & N & _ & _ & _ & O & _).
  assert (D : located (p3 (bus c)) (n3 (bus c)) (out_id (bus c)) (width (bus c))).
  { unfold located. rewrite O. split; reflexivity. }
  pose proof (read_at _ _ H _ _ _ _ _ D V) as Z0.
  destruct (indexed _ _ _ i W ltac:(lia)) as [t [T [E R]]].
  unfold source in Z0.
  rewrite (nth_error_nth _ _ 0 (map_nth_error (pick st (width (bus c))) _ _ T)) in Z0.
  unfold pick in Z0. rewrite E in Z0.
  destruct (read_word _ _ P) as [B0 X].
  destruct (read_word _ _ Q) as [B1 Y].
  assert (K : rd d st (key t) = value (width (bus c)) (sampled st i c)).
  { apply (compute _ _ H _ _ _ _ _ _ R).
    apply resize_same; [lia|unfold sampled; destruct (terminal st i);assumption|].
    pose proof (last_lane i I) as G.
    unfold ev. cbn [evalExpr]. fold (ev d st). unfold gate in G. rewrite G.
    unfold ev,node. cbn [evalExpr]. unfold rd in X,Y. rewrite X,Y.
    unfold sampled. destruct (terminal st i);reflexivity. }
  rewrite (read_eq _ _ _ (proj1 (lookup _ _ H _ _ _ R))) in K.
  cbn [assignment RV.lhs] in K. unfold word at 1 in Z0. rewrite K in Z0. exact Z0.
Qed.
Lemma assertion i j c :
  wiring j c -> (17 <= j <= 70)%nat -> (i < 8)%nat -> selected st i (bus c) ->
  DutTrace.signal st (spec c) (width (bus c)) (sampled st i c) ->
  Forall (DutTrace.guarded st) (nth j checker_ports []).
Proof.
  intros W J I V S. pose proof (bank_value _ _ _ W I V) as B.
  destruct W as (_ & T & _ & _ & _ & p & n & R).
  pose proof (read_at _ _ H _ _ _ _ _ R S) as Y.
  apply (pass _ _ H _ J). unfold target,binding in *.
  destruct (pin_pair j) as [[[[[[p0 n0] k] g] v] e]|]; [|contradiction].
  destruct e; try contradiction.
  match goal with op : VBinOp |- _ => destruct op end; try contradiction.
  destruct e1; try contradiction. destruct e2; try contradiction. destruct T as [-> ->].
  intros _. unfold boundary,same.
  exists (bits (width (bus c)) (sampled st i c)), (bits (width (bus c)) (sampled st i c)).
  split; [exact B|split; [exact Y|reflexivity]].
Qed.
End Route.
Definition lane := Slots.slot.
Theorem on_trace start env snapshots k j c :
  DutTrace.legal start env snapshots k ->
  wiring j c -> (17 <= j <= 70)%nat ->
  DutTrace.signal (fst (snapshots k)) (spec c) (width (bus c))
    (sampled (fst (snapshots k)) (lane (env k)) c) ->
  Forall (DutTrace.guarded (fst (snapshots k))) (nth j checker_ports []).
Proof.
  intros L W J S. destruct (Slots.on_trace _ _ _ _ L) as [I V].
  destruct (at_edge _ _ _ _ L) as [d H].
  exact (assertion _ _ H _ _ _ W J I (V _ (proj1 W)) S).
Qed.
End CsrRoute.
