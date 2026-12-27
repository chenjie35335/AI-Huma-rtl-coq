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
Module SeqCompare.
Definition a st := word st 215200.
Definition b st := word st 215215.
Definition signed x := signExtend 32 x.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (flag st).
Lemma predicates :
  B 215265 (a st =? b st) /\
  B 215250 (negb (a st =? b st)) /\
  B 215240 (signed (a st) <? signed (b st)) /\
  B 215230 (Z.geb (signed (a st)) (signed (b st))) /\
  B 215185 (a st <? b st) /\
  B 215053 (Z.geb (a st) (b st)).
Proof.
  destruct (get _ _ H 215200 32 826 228 ltac:(vm_compute;auto)) as [L X].
  destruct (get _ _ H 215215 32 826 229 ltac:(vm_compute;auto)) as [R Y].
  unfold rd in X,Y.
  split; [|split; [|split; [|split; [|split]]]].
  - apply (compute _ _ H 215265 1 826 368
      (VExprBinOp VBinEq (node 215200) (node 215215)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((a st mod 2^32) =? (b st mod 2^32))))) = value 1 (Z.b2z ((a st) =? (b st)))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct ((a st) =? (b st));reflexivity.
  - apply (compute _ _ H 215250 1 826 367
      (VExprBinOp VBinNEq (node 215200) (node 215215)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb ((a st mod 2^32) =? (b st mod 2^32)))))) = value 1 (Z.b2z (negb ((a st) =? (b st))))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct (negb ((a st) =? (b st)));reflexivity.
  - apply (compute _ _ H 215240 1 826 366
      (VExprBinOp VBinLt (Select.sign (node 215200)) (Select.sign (node 215215))) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (signed (a st mod 2^32) <? signed (b st mod 2^32))))) = value 1 (Z.b2z (signed (a st) <? signed (b st)))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct (signed (a st) <? signed (b st));reflexivity.
  - apply (compute _ _ H 215230 1 826 365
      (VExprBinOp VBinGe (Select.sign (node 215200)) (Select.sign (node 215215))) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (Z.geb (signed (a st mod 2^32)) (signed (b st mod 2^32)))))) = value 1 (Z.b2z (Z.geb (signed (a st)) (signed (b st))))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct (Z.geb (signed (a st)) (signed (b st)));reflexivity.
  - apply (compute _ _ H 215185 1 826 364
      (VExprBinOp VBinLt (node 215200) (node 215215)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((a st mod 2^32) <? (b st mod 2^32))))) = value 1 (Z.b2z ((a st) <? (b st)))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct ((a st) <? (b st));reflexivity.
  - apply (compute _ _ H 215053 1 826 363
      (VExprBinOp VBinGe (node 215200) (node 215215)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,Select.sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. rewrite X,Y.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (Z.geb ((a st mod 2^32)) ((b st mod 2^32)))))) = value 1 (Z.b2z (Z.geb ((a st)) ((b st))))).
    fold (a st) in L. fold (b st) in R.
    rewrite (Z.mod_small _ _ L),(Z.mod_small _ _ R). destruct (Z.geb ((a st)) ((b st)));reflexivity.
Qed.
Definition extend_bit (accept cmp align tail:bool) :=
  if accept then (if cmp then align || tail else tail) else tail.
Lemma route k p n q pq nq c r pr nr t u pt nt cond previous :
  row_at cells p n = Some (assignment k 1 (VExprCond (node q) (node t) (node u))) ->
  row_at cells pt nt = Some (assignment t 1 (VExprCond (node c) (node r) (node u))) ->
  row_at cells pr nr = Some (eqn r (VExprBinOp VBinBOr (node 215170) (node u))) ->
  located pq nq q 1 -> B c cond -> B u previous ->
  B k (extend_bit (F q) cond (F 215170) previous).
Proof.
  intros T V G P C U.
  pose proof (gate_or _ _ H _ _ _ _ _ _ _ G (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto)) U) as R.
  pose proof (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ V C R U) as A.
  exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ T (tap_bit _ _ H _ _ _ P) A U).
Qed.
Definition decision x :=
  let k := LoadHistory.key x in
  if 28771 =? k then Z.geb (a st) (b st) && F 215170 else
  if 24675 =? k then (a st <? b st) && F 215170 else
  if 20579 =? k then Z.geb (signed (a st)) (signed (b st)) && F 215170 else
  if 16483 =? k then (signed (a st) <? signed (b st)) && F 215170 else
  if 4195 =? k then negb (a st =? b st) && F 215170 else
  if 99 =? k then (a st =? b st) && F 215170 else
  if 103 =? k then F 215360 else (111 =? LoadHistory.opcode x) && F 215170.
Definition filtered x :=
  let k := LoadHistory.key x in
  let tail := (111 =? LoadHistory.opcode x) && F 215170 in
  let jr := if 103 =? k then F 215360 || tail else tail in
  let eq := extend_bit (99 =? k) (a st =? b st) (F 215170) jr in
  let ne := extend_bit (4195 =? k) (negb (a st =? b st)) (F 215170) eq in
  let lt := extend_bit (16483 =? k) (signed (a st) <? signed (b st)) (F 215170) ne in
  let ge := extend_bit (20579 =? k) (Z.geb (signed (a st)) (signed (b st))) (F 215170) lt in
  let lu := extend_bit (24675 =? k) (a st <? b st) (F 215170) ge in
  extend_bit (28771 =? k) (Z.geb (a st) (b st)) (F 215170) lu.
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
Lemma branches : B 7200 (decision (word st 209152)).
Proof.
  destruct predicates as (C0 & C1 & C2 & C3 & C4 & C5).
  pose proof (gate_and _ _ H 1645 481 923 211242 215170 _ _ ltac:(vm_compute;reflexivity)
    (SeqDecode.jal _ _ H) (tap_bit _ _ H 215170 478 199 ltac:(vm_compute;auto))) as X1645.
  pose proof (gate_or _ _ H 4398 827 4 215360 1645 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 215360 826 740 ltac:(vm_compute;auto)) X1645) as X4398.
  pose proof (decode_eq _ _ H 209793 198 158 103 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209793.
  pose proof (ReadRoute.logic_mux _ _ H 5184 827 148 209793 4398 1645 _ _ _
    ltac:(vm_compute;reflexivity) X209793 X4398 X1645) as X5184.
  pose proof (route 6115 827 566 209777 198 157 215265 5950 827 290 6012 5184 827 429 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C0 X5184) as X6115.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209777 198 157 99
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X6115.
  pose proof (route 6344 827 876 209772 198 156 215250 6177 827 670 6240 6115 827 773 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C1 X6115) as X6344.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209772 198 156 4195
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X6344.
  pose proof (route 6570 828 147 209769 198 155 215240 6406 827 983 6467 6344 828 43 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C2 X6344) as X6570.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209769 198 155 16483
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X6570.
  pose proof (route 6799 828 459 209754 198 154 215230 6634 828 250 6695 6570 828 354 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C3 X6570) as X6799.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209754 198 154 20579
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X6799.
  pose proof (route 7027 828 789 209749 198 153 215185 6861 828 569 6923 6799 828 678 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C4 X6799) as X7027.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209749 198 153 24675
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X7027.
  pose proof (route 7200 829 881 209744 198 152 215053 7089 828 898 7125 7027 829 307 _ _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C5 X7027) as X7200.
  rewrite (ReadRoute.bit_value _ _ _ _ (decode_eq _ _ H 209744 198 152 28771
    ltac:(vm_compute;reflexivity) ltac:(lia))) in X7200.
  unfold hit in X7200. rewrite LoadHistory.canonical in X7200.
  rewrite <- priority. exact X7200.
Qed.
End Run.
End SeqCompare.
