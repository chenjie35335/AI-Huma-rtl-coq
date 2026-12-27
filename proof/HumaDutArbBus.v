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
From Huma Require Import HumaDutStqWrite.
Module ArbBus.
Inductive bus :=
| Zero (n:Z)
| Wire (n:Z) (t:tap)
| Cat (l r:bus).
Fixpoint width b :=
  match b with Zero n | Wire n _ => n | Cat l r => width l + width r end.
Fixpoint expr b :=
  match b with Zero n => RV.lit n 0 | Wire n t => tap_expr n t
  | Cat l r => join (width l + width r) (width r) (expr l) (expr r) end.
Fixpoint val st b :=
  match b with Zero _ => 0 | Wire n t => pick st n t
  | Cat l r => parts (val st l) (val st r) (width l) (width r) end.
Fixpoint valid b :=
  match b with Zero n => 0<n | Wire n t => 0<n /\ proper n t
  | Cat l r => valid l /\ valid r /\ 0<width l /\ 0<width r<2^32 end.
Lemma range x y w n : 0<w -> 0<n -> 0<=parts x y w n<2^(w+n).
Proof.
  intros W N. unfold parts. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)) as P.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)) as Q.
  pose proof (Z.mod_pos_bound x _ P). pose proof (Z.mod_pos_bound y _ Q).
  assert (L:0<=x mod 2^w*2^n<2^(w+n)) by (rewrite Z.pow_add_r by lia;nia).
  assert (M:0<=y mod 2^n<2^(w+n)) by (rewrite Z.pow_add_r by lia;nia).
  assert (D:Z.lor (x mod 2^w*2^n) (y mod 2^n) mod 2^(w+n) =
       Z.lor (x mod 2^w*2^n) (y mod 2^n)).
  { rewrite <- Z.land_ones,Z.land_lor_distr_l,!Z.land_ones,(Z.mod_small _ _ L),(Z.mod_small _ _ M) by lia.
    reflexivity. }
  rewrite <- D. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg;lia.
Qed.
Lemma evaluate d st b : observed d st -> valid b -> Select.good d st (width b) (expr b) (val st b).
Proof.
  intros H. induction b as [n|n t|l X r Y];cbn [valid width expr val].
  - intros N. split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
  - intros [N T]. exact (good_tap _ _ H _ _ N T).
  - intros (L & R & W & N). split;[apply range;lia|].
    exact (join_value _ _ _ _ _ _ _ _ W N (proj2 (X L)) (proj2 (Y R))).
Qed.
Definition from_output k p n b :=
  row_at cells p n = Some (assignment k (width b)
    (VExprCond (node 2) (expr b) (RV.lit (width b) 0))).
Lemma driven d st b k p n rst :
  observed d st -> rd d st 2 = value 1 (Z.b2z rst) ->
  valid b -> 0<width b -> from_output k p n b ->
  word st k = if rst then val st b else 0.
Proof.
  intros H R V W D. destruct (evaluate _ _ _ H V) as [B E].
  pose proof (masked_value d st H (L k p n) (width b) (expr b) rst _ D W B R E) as T.
  assert (P:located p n k (width b)) by (unfold located;rewrite D;split;reflexivity).
  change (rd d st k = value (width b) (if rst then val st b else 0)) in T.
  rewrite (proj1 (typed _ _ H _ _ _ _ P)) in T. unfold word. rewrite T. reflexivity.
Qed.
Fixpoint field b i n :=
  match b with
  | Zero m => if i+n <=? m then Some None else None
  | Wire m t => if (i =? 0) && (n =? m) then Some (Some t) else None
  | Cat l r => if i+n <=? width r then field r i n else
    if width r <=? i then field l (i-width r) n else None
  end.
Definition read st n (t:option tap) := match t with Some x => pick st n x | None => 0 end.
Lemma slice d st b i n t :
  observed d st -> valid b -> 0<=i -> 0<n -> i+n<=width b -> field b i n = Some t ->
  StqWrite.cut (val st b) i n = read st n t.
Proof.
  intros H. revert i. induction b as [m|m x|l X r Y];intros i V I N W F;
    cbn [val width field valid] in *.
  - destruct (_ <=? _) in F;[|discriminate]. injection F as <-.
    unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
    rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
  - destruct ((_ =? _) && _) eqn:T;[|discriminate]. injection F as <-.
    apply andb_true_iff in T as [D E]. apply Z.eqb_eq in D,E. subst i m.
    rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (good_tap _ _ H _ _ N (proj2 V))).
  - destruct V as (L & R & A & B).
    destruct (i+n <=? width r) eqn:G.
    + apply Z.leb_le in G. rewrite StqWrite.cut_split by lia.
      rewrite (proj2 (Z.ltb_lt i (width r)) ltac:(lia)). exact (Y _ R I N G F).
    + destruct (width r <=? i) eqn:T;[|discriminate]. apply Z.leb_le in T.
      rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_ge _ _) T). apply X;auto;lia.
Qed.
End ArbBus.
