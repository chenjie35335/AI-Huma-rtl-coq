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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Module ReadTree.
Import Bus LoadLogic ReadZero Pack Select.

(* A chain of conditional assignments returns the same value for every
   enabled operation. The read-enable chain is a disjunction of those
   operation bits. Both are certified against native gate locations. *)
Definition action := (link * link)%type.
Definition front (xs : list action) :=
  match xs with [] => RV.lit 5 0 | (_,q) :: _ => op q end.
Definition tests (xs : list action) := map (fun xy => id (fst xy)) xs.
Definition any st xs := existsb (flag st) xs.
Fixpoint chain (v : RV.expr) xs :=
  match xs with
  | [] => True
  | (g,q) :: ys =>
    atwidth g 1 /\ drives q 5 (VExprCond (op g) v (front ys)) /\ chain v ys
  end.
Definition head (xs : list action) :=
  match xs with [] => 0 | (_,q) :: _ => id q end.
Fixpoint disjunction (xs : list action) :=
  match xs with
  | [] => False
  | (g,q)::ys => atwidth g 1 /\
      (match ys with
       | [] => id g = id q
       | _::_ => drives q 1 (VExprBinOp VBinBOr (op g) (node (head ys))) /\ disjunction ys
       end)
  end.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma select xs v x : chain v xs -> G 5 v x ->
  G 5 (front xs) (if any st (tests xs) then x else 0).
Proof.
  intros C V. induction xs as [|[g q] ys IH].
  - split; [cbn;lia|reflexivity].
  - destruct C as [T [Q C]]. specialize (IH C).
    pose proof (tap_bit _ _ H _ _ _ T) as A.
    pose proof (mux _ _ H _ _ _ 5 _ _ _ _ _ _ Q ltac:(lia) A V IH) as M.
    change (G 5 (op q) (if flag st (id g) || any st (tests ys) then x else 0)).
    destruct (flag st (id g));exact M.
Qed.
Lemma asserted xs : disjunction xs -> B (head xs) (any st (tests xs)).
Proof.
  induction xs as [|[g q] ys IH]; [contradiction|].
  intros [T C]. pose proof (tap_bit _ _ H _ _ _ T) as A.
  change (B (id q) (flag st (id g) || any st (tests ys))).
  destruct ys as [|h zs].
  - change (B (id q) (flag st (id g) || false)). rewrite orb_false_r,<- C. exact A.
  - destruct C as [Q C]. exact (gate_or _ _ H _ _ _ _ _ _ _ Q A (IH C)).
Qed.
Lemma select_bit k p n a b c (x y z:bool) :
  row_at cells p n = Some (assignment k 1 (VExprCond (node a) b c)) ->
  B a x -> G 1 b (Z.b2z y) -> G 1 c (Z.b2z z) ->
  B k (if x then y else z).
Proof.
  intros T X Y Z0. pose proof (proj2 (mux _ _ H _ _ _ 1 _ _ _ _ _ _ T ltac:(lia) X Y Z0)) as U.
  destruct x;exact U.
Qed.
Lemma good_bit k b : B k b -> G 1 (node k) (Z.b2z b).
Proof. intros R. split;[destruct b;cbn;lia|exact R]. Qed.
End Run.
Lemma any_in st xs ys : incl xs ys -> any st xs = true -> any st ys = true.
Proof.
  unfold any. intros F E. apply existsb_exists in E as [k [K B]].
  apply existsb_exists. exists k;auto.
Qed.
Definition covers (xs ys:list Z) := forallb (fun k => existsb (Z.eqb k) ys) xs.
Lemma subset xs ys : covers xs ys = true -> incl xs ys.
Proof.
  unfold covers. rewrite forallb_forall. intros H k K. specialize (H k K).
  apply existsb_exists in H as [j [J E]]. now apply Z.eqb_eq in E as ->.
Qed.
End ReadTree.
