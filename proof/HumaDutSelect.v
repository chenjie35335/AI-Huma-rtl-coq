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

From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack.
Import Frame NativeStore Pack.
Module Select.
Definition inv := VExprUniOp VUniNeg (RV.resize 4 (join 4 3 (RV.lit 1 0) (node 20))).
Definition sign (e : RV.expr) := VExprSystemTfCall VSystemTfSigned [e].
Definition bound := VExprBinOp VBinGe (sign (node 106609)) (sign (RV.lit 4 8)).
Definition high := VExprPriSelectConstRange (node 106609) (RV.num 3) (RV.num 3).
Definition tree w a b c d e f g h :=
  join (8*w) (4*w)
    (join (4*w) (2*w) (join (2*w) w a b) (join (2*w) w c d))
    (join (4*w) (2*w) (join (2*w) w e f) (join (2*w) w g h)).
Definition tree_of w (xs:list RV.expr) :=
  match xs with
  | [a;b;c;d;e;f;g;h] => tree w a b c d e f g h
  | _ => RV.lit 1 0 end.
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Local Notation R := (rd d st).
Local Notation E := (ev d st).
Definition control i := E (low 106609 3) = value 3 (7-Z.of_nat i) /\
  E high = value 1 1 /\ R 106618 = value 1 1.
Lemma selector i : (i < 8)%nat -> R 20 = value 3 (Z.of_nat i) -> control i.
Proof.
  intros I S.
  assert (A : R 106609 = value 4 (15-Z.of_nat i)).
  { apply (compute _ _ H 106609 4 13 402 inv _ ltac:(vm_compute; reflexivity)).
    unfold ev,inv,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
    unfold rd in S. rewrite S. do 8 (destruct i; [reflexivity|]). lia. }
  unfold rd in A.
  split; [|split].
  - unfold ev,low,node. cbn [evalExpr]. rewrite A. do 8 (destruct i; [reflexivity|]). lia.
  - unfold ev,high,node. cbn [evalExpr]. rewrite A. do 8 (destruct i; [reflexivity|]). lia.
  - apply (compute _ _ H 106618 1 57 68 bound _ ltac:(vm_compute; reflexivity)).
    unfold ev,bound,sign,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
    rewrite A. do 8 (destruct i; [reflexivity|]). lia.
Qed.
Definition good w e v := 0 <= v < 2^w /\ E e = value w v.
Lemma packed8 w a b c t e f g h va vb vc vt ve vf vg vh :
  0 < w <= 32 ->
  good w a va -> good w b vb -> good w c vc -> good w t vt ->
  good w e ve -> good w f vf -> good w g vg -> good w h vh ->
  packed d st w (8*w) (tree w a b c t e f g h) [va;vb;vc;vt;ve;vf;vg;vh].
Proof.
  intros W [A AA] [B BB] [C CC] [T TT] [E0 EE] [F FF] [G GG] [J JJ].
  assert (P : 0 < w) by lia.
  pose proof (branch d st w w a b [va] [vb] ltac:(lia)
    (leaf _ _ _ _ _ P A AA) (leaf _ _ _ _ _ P B BB)) as AB.
  pose proof (branch d st w w c t [vc] [vt] ltac:(lia)
    (leaf _ _ _ _ _ P C CC) (leaf _ _ _ _ _ P T TT)) as CT.
  pose proof (branch d st w w e f [ve] [vf] ltac:(lia)
    (leaf _ _ _ _ _ P E0 EE) (leaf _ _ _ _ _ P F FF)) as EF.
  pose proof (branch d st w w g h [vg] [vh] ltac:(lia)
    (leaf _ _ _ _ _ P G GG) (leaf _ _ _ _ _ P J JJ)) as GH.
  pose proof (branch d st w (2*w) _ _ _ _ ltac:(lia) AB CT) as L.
  pose proof (branch d st w (2*w) _ _ _ _ ltac:(lia) EF GH) as U.
  replace (2*(2*w)) with (4*w) in L,U by lia.
  pose proof (branch d st w (4*w) _ _ _ _ ltac:(lia) L U) as K.
  replace (2*(4*w)) with (8*w) in K by lia. exact K.
Qed.
Lemma tree_values w xs ys :
  0 < w <= 32 -> List.length xs = 8%nat -> Forall2 (good w) xs ys ->
  packed d st w (8*w) (tree_of w xs) ys.
Proof.
  intros W L F.
  do 8 (destruct xs; [discriminate|]; inversion F as [|? ? ? ? A0 F0]; subst; clear F; rename F0 into F;
    let n := fresh "G" in rename A0 into n; cbn [List.length] in L; injection L as L).
  destruct xs; [|discriminate]. inversion F; subst. apply packed8;assumption.
Qed.
Definition available w e := exists v, good w e v.
Definition extract w e :=
  match E e with Sret v => zof (hbits v) mod 2^w | Fail _ => 0 end.
Lemma all_values w xs : Forall (available w) xs ->
  Forall2 (good w) xs (map (extract w) xs).
Proof.
  induction 1 as [|e xs [x [B A]] T U]; [constructor|].
  constructor; [|exact U]. unfold extract. rewrite A.
  change (good w e (x mod 2^w)). rewrite (Z.mod_small _ _ B). exact (conj B A).
Qed.
Lemma mux_value k w p n c t f x :
  row_at cells p n = Some (assignment k w (VExprCond c (node t) (node f))) ->
  0 < w -> 0 <= x < 2^w -> E c = value 1 1 ->
  R t = value w x -> (exists u, R f = Sret u) -> R k = value w x.
Proof.
  intros L W X C T [u U]. apply (compute _ _ H _ _ _ _ _ _ L).
  apply resize_same; [exact W|exact X|].
  unfold ev,node. cbn [evalExpr]. unfold ev in C. unfold rd in T,U. rewrite C,T,U. reflexivity.
Qed.
Lemma selected w xs i k m b f g p n q l r t x :
  0 < w <= 32 -> List.length xs = 8%nat ->
  row_at cells p n = Some (assignment k w (shr w (tree_of w xs))) ->
  row_at cells q l = Some (assignment m w (VExprCond (node 106618) (node k) (node f))) ->
  row_at cells r t = Some (assignment b w (VExprCond high (node m) (node g))) ->
  (exists u, R f = Sret u) -> (exists u, R g = Sret u) ->
  Forall (available w) xs -> (i < 8)%nat -> control i ->
  nth_error (map (extract w) xs) i = Some x ->
  DutTrace.signal st b w x.
Proof.
  intros W L K M B F G A I [Q [U V]] N.
  pose proof (tree_values _ _ _ W L (all_values _ _ A)) as P.
  pose proof (select _ _ _ _ _ _ _ W I Q P N) as Shift.
  destruct P as [_ [_ [z [_ S]]]]. pose proof (proj1 (S _ _ N)) as X.
  pose proof (compute _ _ H _ _ _ _ _ _ K Shift) as Y.
  pose proof (mux_value _ _ _ _ _ _ _ _ M (proj1 W) X V Y F) as Z0.
  pose proof (mux_value _ _ _ _ _ _ _ _ B (proj1 W) X U Z0 G) as T.
  split; [exact X|]. rewrite <- (read_eq _ _ b (proj1 (lookup _ _ H _ _ _ B))). exact T.
Qed.
End Run.
End Select.
