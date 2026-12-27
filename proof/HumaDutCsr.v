(* Direct observations on the joined circuit. No standalone sample, guard
   alignment or comparison-value hypotheses are needed for unused CSRs. *)
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep
  HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Module Bank.
Record Frame (d st : State) : Prop := {
  drivers : NS.drivers d st cells;
  observer : NS.drivers d st outputs;
  domain : forall p n e, row_at cells p n = Some e ->
    NS.declared d (RV.lhs e) /\ DutTrace.defined st e;
  layout : forall i, (17 <= i <= 70)%nat -> NS.layout d i
}.
Lemma from_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  exists d, Frame d (fst (snapshots k)).
Proof.
  intros (m & ins & outs & rows & M & I & O & R & _ & _ & Sample).
  pose proof (Sample k (Nat.le_refl k)) as S.
  pose proof (DutTrace.step_from_lfp _ _ _ _ _ _ _ _ S) as Fix.
  pose proof (dut_unique _ _ R O) as N.
  assert (W : Forall NS.wf (rows ++ outs)).
  { apply Forall_app. exact (conj (Shape.pages_wf _ _ R) (Shape.pages_wf _ _ O)). }
  destruct (NS.settled _ _ _ _ _ M I O R W N Fix) as [C Y].
  eexists. constructor; [exact C|exact Y| |exact (layout_priority _ _ _ _ M I O R)].
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as Dom.
  destruct S as [_ [[_ [H _]] _]].
  intros p n e A. pose proof (NS.row_in _ _ _ _ _ R A) as T.
  split; [exact (Dom e (or_introl T))|exact (proj1 (Forall_forall _ _) H e T)].
Qed.

Definition word w x := Sret (HMapBits (Build_SZ x w false)) : trsOk State.
Definition post k w e := RV.Eqn k w false None (RV.resize w e).
Definition typed p n k w :=
  match row_at cells p n with
  | Some (RV.Eqn j a _ None _) => j = k /\ a = w
  | _ => False end.
Definition pin k := if Z.eqb k 0 then RV.lit 32 0 else node k.
Definition zero := RV.lit 32 0.
Definition mux k g t r := post k 32 (VExprCond (node g) t r).
Definition immediate :=
  VExprBinOp VBinBOr (VExprBinOp VBinShl (RV.cast 32 (RV.lit 27 0)) (RV.num 5)) (node 210259).
Section Fixed.
Context {d st : State} (F : Frame d st).
Let read := wfind d [] st HMapEmpty.
Let eval := evalExpr d fmapEmpty [] st HMapEmpty.
Lemma lookup k :
  NS.declared d k -> read k = sfind k st.
Proof. intros [t T]. unfold read, wfind, declfind. cbn [hpos]. rewrite T. reflexivity. Qed.
Lemma defined p n k w : typed p n k w ->
  exists x, DutTrace.signal st k w x /\ read k = word w x.
Proof.
  unfold typed. destruct (row_at cells p n) as [[j a b u e]|] eqn:E; [|contradiction].
  destruct u; [contradiction|]. intros [-> ->].
  destruct (domain _ _ F _ _ _ E) as [D [x H]].
  exists x. split; [exact H|]. rewrite lookup by exact D. exact (proj2 H).
Qed.
Definition available (e : RV.expr) := exists v, eval e = Sret v.
Definition low_word (e : RV.expr) := eval e = word 32 0.
Lemma avail p n k w : typed p n k w -> available (node k).
Proof. intro T. destruct (defined _ _ _ _ T) as [x [_ X]]. eexists; exact X. Qed.
Lemma avail_imm : available (node 210259) -> available immediate.
Proof.
  intros [x X]. unfold immediate, available, eval, RV.cast. cbn [evalExpr sfbits].
  change (read 210259 = Sret x) in X. unfold read in X. unfold node. cbn [evalExpr].
  rewrite X. eexists; reflexivity.
Qed.
Lemma computed p n k w e x :
  row_at cells p n = Some (post k w e) ->
  eval (RV.resize w e) = word w x ->
  read k = word w x.
Proof.
  intros R E. destruct (domain _ _ F _ _ _ R) as [D _].
  rewrite lookup by exact D.
  exact (NS.driver_value _ _ _ _ _ _ _ (drivers _ _ F) R eq_refl D E).
Qed.
Lemma excluded p n k addr :
  row_at cells p n = Some (post k 1 (test (node 216475) (RV.lit 12 addr))) ->
  0 <= addr < 2^12 -> ~ DutTrace.signal st 216475 12 addr ->
  read k = word 1 0.
Proof.
  intros R B L.
  destruct (defined 486%nat 294%nat 216475 12 ltac:(vm_compute; split; reflexivity))
    as [x [H X]].
  apply (computed _ _ _ _ _ _ R).
  unfold eval, test, node, RV.resize, RV.cast. cbn [evalExpr sfbits]. unfold read in X. rewrite X.
  change (eval (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^12) =? (addr mod 2^12))))) = word 1 0).
  rewrite (Z.mod_small x _ (proj1 H)), (Z.mod_small addr _ B).
  assert (x <> addr) as E by (intro A; subst; contradiction).
  rewrite (proj2 (Z.eqb_neq x addr) E). reflexivity.
Qed.
Lemma skip p n k g t f :
  row_at cells p n = Some (mux k g t f) ->
  read g = word 1 0 -> available t -> low_word f -> low_word (node k).
Proof.
  intros R G [v T] E. apply (computed _ _ _ _ _ _ R).
  unfold eval, RV.resize, RV.cast. cbn [evalExpr sfbits]. fold eval.
  unfold low_word in E. rewrite T,E. unfold node, eval. cbn [evalExpr].
  unfold read in G. rewrite G. reflexivity.
Qed.
Lemma both p n k g t f :
  row_at cells p n = Some (mux k g t f) ->
  available (node g) -> low_word t -> low_word f -> low_word (node k).
Proof.
  intros R [b B] T E. apply (computed _ _ _ _ _ _ R).
  unfold eval, RV.resize, RV.cast. cbn [evalExpr sfbits]. fold eval.
  unfold low_word in E,T. rewrite B,T,E. destruct (sz_is_zero (hbits b)); reflexivity.
Qed.
End Fixed.
End Bank.
