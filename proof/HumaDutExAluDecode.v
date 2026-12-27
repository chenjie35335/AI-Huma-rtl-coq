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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect HumaDutExMulMask
 HumaDutExMulWinner HumaDutStatusBits.
Module ExAluDecode.
Import ExAlu ExAluLogic.
(* The RV32 R-type decode has three multi-bit fields. In register form
   immediate-only unary operations are disabled before their five-bit
   immediate comparisons affect the control bus. *)
Inductive field := Function3 | Function7 | Uop | WordForm | Immediate | Alternate.
Record spec := Spec { f3:link; f7:link; uop:link; isword:link; immform:link }.
Definition width f := match f with Function3 => 3 | Function7 => 7 | Uop => 5 | _ => 1 end.
Definition value_of c f :=
  match f with
  | Function3 => code c | Function7 => funct7 c | Uop => 1
  | Alternate => bitSlice (funct7 c) 5 6 | _ => 0 end.
Definition port s f :=
  match f with
  | Function3 => ExAluTree.plain (f3 s) 3 | Function7 => ExAluTree.plain (f7 s) 7
  | Uop => ExAluTree.plain (uop s) 5 | WordForm => ExAluTree.plain (isword s) 1
  | Immediate => ExAluTree.plain (immform s) 1 | Alternate => ReadZero.t (f7 s) 7 5 end.
Definition args st s c :=
  word st (id (f3 s)) = code c /\ word st (id (f7 s)) = funct7 c /\
  word st (id (uop s)) = 1 /\ word st (id (isword s)) = 0 /\ word st (id (immform s)) = 0.
Definition fields s := forall f, proper (width f) (port s f).
Definition pin s f := tap_expr (width f) (port s f).
Inductive expr :=
  | Input (f:field)
  | Free (k:link)
  | Eq (k:link) (f:field) (z:Z)
  | Neg (k:link) (e:expr)
  | Gate (k:link) (both:bool) (e g:expr).
Definition ref s t :=
  match t with Input f => pin s f | Free k | Eq k _ _ | Neg k _ | Gate k _ _ _ => op k end.
Definition condition s f z :=
  if z =? 0 then VExprUniOp VUniNot (pin s f)
  else VExprBinOp VBinEq (pin s f) (RV.lit (width f) z).
Definition binary (both:bool) e g : RV.expr := VExprBinOp (if both then VBinLAnd else VBinLOr) e g.
Fixpoint valid s t :=
  match t with
  | Input f => width f=1
  | Free k => atwidth k 1
  | Eq k f z => 0<=z<2^(width f) /\ drives k 1 (condition s f z)
  | Neg k e => valid s e /\ drives k 1 (VExprUniOp VUniNot (ref s e))
  | Gate k both e g => valid s e /\ valid s g /\ drives k 1 (binary both (ref s e) (ref s g))
  end.
Fixpoint eval st c t :=
  match t with
  | Input f => value_of c f =? 1
  | Free k => flag st (id k)
  | Eq k f z => value_of c f =? z
  | Neg k e => negb (eval st c e)
  | Gate k both e g => if both then eval st c e && eval st c g else eval st c e || eval st c g
  end.
Inductive block := Cell (e:expr) | Join (a b:block).
Fixpoint size t := match t with Cell _ => 1 | Join a b => size a + size b end.
Fixpoint emit s t := match t with
  | Cell e => ref s e
  | Join a b => join (size a+size b) (size b) (emit s a) (emit s b) end.
Fixpoint bits st c t :=
  match t with
  | Cell e => Z.b2z (eval st c e)
  | Join a b => parts (bits st c a) (bits st c b) (size a) (size b) end.
Fixpoint checked s t :=
  match t with
  | Cell e => valid s e
  | Join a b => 0<size a /\ 0<size b<2^32 /\ checked s a /\ checked s b end.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variables (s:spec) (c:kind).
Hypotheses (W:fields s) (F:args st s c).
Local Notation E := (ev d st).
Lemma read f : Select.good d st (width f) (pin s f) (value_of c f).
Proof.
  pose proof (good_tap _ _ H (width f) _ ltac:(destruct f;cbn;lia) (W f)) as A.
  assert (P:pick st (width f) (port s f)=value_of c f).
  { destruct F as (X & Y & U & V & B). destruct f;try assumption.
    change (bitSlice (word st (id (f7 s))) 5 6 = bitSlice (funct7 c) 5 6). now rewrite Y. }
  rewrite P in A. exact A.
Qed.
Lemma comparison k f z :
  0<=z<2^(width f) -> drives k 1 (condition s f z) ->
  E (op k)=value 1 (Z.b2z (value_of c f =? z)).
Proof.
  intros Z T. destruct (read f) as [X P].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  unfold condition. destruct (z =? 0) eqn:D.
  - apply Z.eqb_eq in D. subst z. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
    rewrite P. destruct c,f;reflexivity.
  - unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite P.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (value_of c f mod 2^(width f) =? z mod 2^(width f))))) =
      value 1 (Z.b2z (value_of c f =? z))).
    rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Z). destruct (value_of c f =? z);reflexivity.
Qed.
Lemma evaluate e : valid s e -> E (ref s e)=value 1 (Z.b2z (eval st c e)).
Proof.
  induction e;cbn [valid ref eval].
  - intro L. pose proof (proj2 (read f)) as A. rewrite L in A. rewrite A.
    destruct f,c;reflexivity || discriminate.
  - intro T. exact (tap_bit _ _ H _ _ _ T).
  - intros [Z T]. exact (comparison _ _ _ Z T).
  - intros [T D]. specialize (IHe T). apply (Frame.compute _ _ H _ _ _ _ _ _ D).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite IHe. destruct (eval st c e);reflexivity.
  - intros [X [Y D]]. specialize (IHe1 X). specialize (IHe2 Y).
    apply (Frame.compute _ _ H _ _ _ _ _ _ D).
    unfold ev,binary,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite IHe1,IHe2.
    destruct both,(eval st c e1),(eval st c e2);reflexivity.
Qed.
Lemma encoded t : checked s t -> Select.good d st (size t) (emit s t) (bits st c t).
Proof.
  induction t;cbn [checked emit bits size].
  - intro T. split;[destruct (eval st c e);cbn;lia|exact (evaluate e T)].
  - intros (X & Y & A & B). split;[apply StatusBits.bound;lia|].
    exact (join_value d st _ _ _ _ _ _ X Y (proj2 (IHt1 A)) (proj2 (IHt2 B))).
Qed.
End Run.
End ExAluDecode.
