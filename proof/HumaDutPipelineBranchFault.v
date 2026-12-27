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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutReadTree.
Import NpcFault.
From Huma Require Import HumaDutLdStep.
Module PipelineBranchFault.
Import SeqCompare.
Section Logic.
Variables (a0 b0:Z) (rel ind:bool).
Definition decision x :=
  let k := LoadHistory.key x in
  if 28771 =? k then Z.geb a0 b0 && negb rel else
  if 24675 =? k then (a0 <? b0) && negb rel else
  if 20579 =? k then Z.geb (signed a0) (signed b0) && negb rel else
  if 16483 =? k then (signed a0 <? signed b0) && negb rel else
  if 4195 =? k then negb (a0 =? b0) && negb rel else
  if 99 =? k then (a0 =? b0) && negb rel else
  if 103 =? k then negb ind else (111 =? LoadHistory.opcode x) && negb rel.
Definition filtered x :=
  let k := LoadHistory.key x in
  let tail := (111 =? LoadHistory.opcode x) && negb rel in
  let jr := if 103 =? k then negb ind || tail else tail in
  let eq := extend_bit (99 =? k) (a0 =? b0) (negb rel) jr in
  let ne := extend_bit (4195 =? k) (negb (a0 =? b0)) (negb rel) eq in
  let lt := extend_bit (16483 =? k) (signed a0 <? signed b0) (negb rel) ne in
  let ge := extend_bit (20579 =? k) (Z.geb (signed a0) (signed b0)) (negb rel) lt in
  let lu := extend_bit (24675 =? k) (a0 <? b0) (negb rel) ge in
  extend_bit (28771 =? k) (Z.geb a0 b0) (negb rel) lu.
Lemma priority x : filtered x = decision x.
Proof.
  unfold filtered,decision. rewrite <- SeqFetch.key_low.
  generalize (LoadHistory.key x). intro k.
  destruct (28771 =? k) eqn:T; [|destruct (24675 =? k) eqn:U;
    [|destruct (20579 =? k) eqn:V; [|destruct (16483 =? k) eqn:W;
    [|destruct (4195 =? k) eqn:X; [|destruct (99 =? k) eqn:Y;
    [|destruct (103 =? k) eqn:Z;[|reflexivity]]]]]]].
  all: match goal with E : (_ =? ?kk) = true |- _ => apply Z.eqb_eq in E; subst kk end;
    unfold extend_bit; repeat rewrite orb_false_r; try reflexivity.
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end;reflexivity.
Qed.
End Logic.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Local Notation G := (Select.good d st).
Local Notation F := (flag st).
Local Notation pin := (NpcFault.pin d st H).
Lemma merge k p n q c t pt nt r pr nr u x y z :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node t) (node u))) ->
  row_at cells pt nt = Some (assignment t 1 (VExprCond (node c) (node r) (node u))) ->
  row_at cells pr nr = Some (assignment r 1 (VExprCond (node 215170) (node u) (RV.lit 1 1))) ->
  B q x -> B c y -> B u z ->
  B k (extend_bit x y (negb (F 215170)) z).
Proof.
  intros T U V X Y Z.
  assert (O : G 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit d st H _ _ _ _ _ _ _ _ true V
    (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto)) (ReadTree.good_bit _ _ _ _ Z) O) as J.
  pose proof (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ U Y J Z) as Z0.
  pose proof (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ T X Z0 Z) as W.
  unfold extend_bit. destruct x,y,(F 215170);exact W.
Qed.
Lemma tree:B 215609 (decision (a st) (b st) (F 215170) (F 215360) (word st 209152)).
Proof.
  rewrite <-priority.
  destruct (SeqCompare.predicates d st H) as (C0 & C1 & C2 & C3 & C4 & C5).
  assert (Z0 : G 1 (RV.lit 1 0) (Z.b2z false)) by (split;[cbn;lia|reflexivity]).
  assert (O : G 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadTree.select_bit d st H 215370 481 924 215170 (RV.lit 1 0) (RV.lit 1 1) _ false true
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto)) Z0 O) as P.
  pose proof (gate_and d st H 215385 483 66 211242 215370 _ _
    ltac:(vm_compute;reflexivity) (SeqDecode.jal d st H) P) as Tail.
  pose proof (ReadTree.select_bit d st H 215395 827 41 215360 (node 215385) (RV.lit 1 1) _ _ true
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 215360 826 740 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ Tail) O) as Jr.
  replace (if F 215360 then _ else true) with
    (negb (F 215360) || ((111 =? LoadHistory.opcode (word st 209152)) && negb (F 215170))) in Jr
    by (destruct (F 215360),(F 215170);reflexivity).
  pose proof (ReadRoute.logic_mux _ _ H 215406 827 185 209793 215395 215385 _ _ _
    ltac:(vm_compute;reflexivity) (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia)) Jr Tail) as X215406.
  pose proof (merge 215439 827 569 209777 215265 215429 827 464 215414 827 326 215406 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209777 198 157 99 ltac:(vm_compute;reflexivity) ltac:(lia)) C0 X215406) as X215439.
  pose proof (merge 215474 827 879 209772 215250 215464 827 776 215449 827 673 215439 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209772 198 156 4195 ltac:(vm_compute;reflexivity) ltac:(lia)) C1 X215439) as X215474.
  pose proof (merge 215508 828 150 209769 215240 215493 828 46 215485 827 986 215474 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209769 198 155 16483 ltac:(vm_compute;reflexivity) ltac:(lia)) C2 X215474) as X215508.
  pose proof (merge 215544 828 462 209754 215230 215529 828 357 215519 828 253 215508 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209754 198 154 20579 ltac:(vm_compute;reflexivity) ltac:(lia)) C3 X215508) as X215544.
  pose proof (merge 215574 828 792 209749 215185 215565 828 681 215554 828 572 215544 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209749 198 153 24675 ltac:(vm_compute;reflexivity) ltac:(lia)) C4 X215544) as X215574.
  pose proof (merge 215609 829 884 209744 215053 215599 829 310 215589 828 901 215574 _ _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    (decode_eq _ _ H 209744 198 152 28771 ltac:(vm_compute;reflexivity) ltac:(lia)) C5 X215574) as X215609.
  unfold hit in X215609. rewrite LoadHistory.canonical in X215609. exact X215609.
Qed.
Theorem exact:PhysicalGuard.active st -> word st 208728=0 -> LoadDecode.accepted st=true ->
 (word st 215646=0 <-> decision (a st) (b st) (F 215170) (F 215360) (word st 209152)=false).
Proof.
 intros A I Fetch.
  pose proof (tap_bit _ _ H 209125 191 81 ltac:(vm_compute;auto)) as Y.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as Q.
  assert (V : B 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (gate_and _ _ H 215624 830 393 209125 215609 _ _ ltac:(vm_compute;reflexivity)
    Y tree) as X.
  pose proof (gate_and _ _ H 215635 830 873 104581 215624 _ _ ltac:(vm_compute;reflexivity) V X) as P.
  pose proof (gate_drop _ _ H 215646 831 154 208728 215635 _ _ ltac:(vm_compute;reflexivity) Q P) as W.
  pose proof (ReadRoute.bit_value _ _ _ _ W) as E.
  unfold LoadDecode.accepted in Fetch. unfold flag at 1 2 in Fetch. rewrite I in Fetch. change ((word st 209125 =? 1)=true) in Fetch. unfold flag at 1 2 3 in E. rewrite I,Fetch in E.
  split.
  - intro Zero. rewrite Zero in E. exact (eq_sym E).
  - intro Z. apply (LdStep.zero _ _ H 215646 831 154 ltac:(vm_compute;auto)). unfold flag at 1. now rewrite E,Z.
Qed.
End Run.
End PipelineBranchFault.
