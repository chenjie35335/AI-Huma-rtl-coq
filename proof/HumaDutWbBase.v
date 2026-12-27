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
Module WbBase.
Import PhysicalGuard.
Definition bits w z := Sret (HMapBits (Build_SZ z w false)) : trsOk State.
Definition raw k w e := RV.Eqn k w false None (RV.resize w e).
Definition typed_word p n k w :=
  match row_at cells p n with
  | Some (RV.Eqn j u _ None _) => j = k /\ u = w
  | _ => False end.
Definition table d st := forall p n e, row_at cells p n = Some e ->
    NS.declared d (RV.lhs e) /\ DutTrace.defined st e.
Definition pin d st k w z := wfind d [] st HMapEmpty k = bits w z.
Definition valid d st k w := exists z, 0 <= z < 2^w /\ pin d st k w z.
Lemma observed_pin d st k w z :
  pin d st k w z -> sfind k st = bits w z.
Proof. unfold pin,wfind,declfind. cbn [hpos]. destruct (haccessO d k); [auto|discriminate]. Qed.
Lemma valid_pin d st k w :
  valid d st k w -> forall z, DutTrace.signal st k w z -> pin d st k w z.
Proof.
  intros (x & _ & P) z [_ E]. pose proof (observed_pin _ _ _ _ _ P) as F.
  rewrite E in F. now injection F as ->.
Qed.
Lemma resized x : 0 <= x < 2^32 ->
  bits 32 (Z.land ((x mod 2^32) mod 2^32) (Z.ones 32)) = bits 32 x.
Proof. intro X. rewrite Z.land_ones by lia. now rewrite !Zmod_mod, (Z.mod_small _ _ X). Qed.

Section Frame.
Variables (d st : State).
Hypotheses (C : NS.drivers d st cells) (D : table d st).
Lemma word p n k w : typed_word p n k w -> valid d st k w.
Proof.
  unfold typed_word. destruct (row_at cells p n) as [[j u c a e]|] eqn:E; [|contradiction].
  destruct a; [contradiction|]. intros [-> ->].
  destruct (D _ _ _ E) as [[t T] [x [B X]]].
  exists x. split; [exact B|].
  unfold pin,wfind,declfind. cbn [hpos]. cbn [RV.lhs] in T. rewrite T. exact X.
Qed.
Lemma driven p n k w e z :
  row_at cells p n = Some (raw k w e) ->
  NS.rhs d st (raw k w e) = bits w z -> pin d st k w z.
Proof.
  intros R E. pose proof (proj1 (D _ _ _ R)) as L.
  pose proof (NS.driver_value _ _ _ _ _ _ _ C R eq_refl L E) as V.
  destruct L as [t T]. unfold pin,wfind,declfind. cbn [hpos].
  cbn [raw RV.lhs] in T. rewrite T. exact V.
Qed.
Lemma nonzero p n k a x :
  row_at cells p n = Some (eqn k (VExprUniOp VUniOr (node a))) ->
  0 <= x < 32 -> pin d st a 5 x -> read d st k (negb (x =? 0)).
Proof.
  intros R X A. apply (computed _ _ C D _ _ _ _ _ R).
  unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr sfbits]. unfold pin in A. rewrite A.
  change (bits 1 (Z.land ((Z.b2z (negb ((x mod 2^5) =? 0)) mod 2) mod 2) 1) = one (Z.b2z (negb (x =? 0)))).
  rewrite (Z.mod_small x (2^5) X). destruct (x =? 0); reflexivity.
Qed.
Lemma flip p n k a b :
  row_at cells p n = Some (eqn k (VExprUniOp VUniNeg (RV.resize 1 (node a)))) ->
  read d st a b -> read d st k (negb b).
Proof.
  intros R A. apply (computed _ _ C D _ _ _ _ _ R).
  unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr sfbits]. unfold read in A. rewrite A.
  destruct b; reflexivity.
Qed.
Lemma match_address p n k i addr :
  row_at cells p n = Some (eqn k (test (RV.lit 5 i) (node 100712))) ->
  0 <= i < 2^5 -> 0 <= addr < 2^5 -> pin d st 100712 5 addr ->
  read d st k (i =? addr).
Proof.
  intros R I A P. apply (computed _ _ C D _ _ _ _ _ R).
  unfold NS.rhs,eqn,RV.resize,RV.cast,test,node. cbn [RV.rhs evalExpr sfbits]. unfold pin in P. rewrite P.
  change (bits 1 (Z.land ((Z.b2z ((i mod 2^5) =? (addr mod 2^5)) mod 2) mod 2) 1) = one (Z.b2z (i =? addr))).
  rewrite (Z.mod_small _ _ I), (Z.mod_small _ _ A). destruct (i =? addr); reflexivity.
Qed.
Definition mux32 k b t f := raw k 32 (VExprCond (node b) (node t) (node f)).
Lemma choose p n k b t f sel x y :
  row_at cells p n = Some (mux32 k b t f) -> read d st b sel ->
  0 <= x < 2^32 -> 0 <= y < 2^32 -> pin d st t 32 x -> pin d st f 32 y ->
  pin d st k 32 (if sel then x else y).
Proof.
  intros R B X Y T F. apply (driven _ _ _ _ _ _ R).
  unfold NS.rhs,raw,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr sfbits].
  unfold read in B. unfold pin in T,F. rewrite B,F,T. destruct sel; apply resized; assumption.
Qed.
End Frame.

Lemma low32 d st x :
  0 <= x < 2^63 -> pin d st 99998 63 x ->
  evalExpr d fmapEmpty [] st HMapEmpty (low 99998 32) = bits 32 (x mod 2^32).
Proof.
  intros X P. unfold low,node. cbn [evalExpr]. unfold pin in P. rewrite P.
  change (bits 32 (bitSlice (x mod 2^63) 0 32) = bits 32 (x mod 2^32)).
  unfold bitSlice. rewrite (Z.mod_small _ _ X). rewrite Z.shiftr_0_r. change (bits 32 (Z.land x (Z.ones 32)) = bits 32 (x mod 2^32)). now rewrite Z.land_ones by lia.
Qed.
End WbBase.
