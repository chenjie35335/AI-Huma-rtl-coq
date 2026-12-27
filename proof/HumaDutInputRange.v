From Coq Require Import List ZArith Bool PrimString.
From HumaDut Require Import HumaCircuit HumaRTLIL.
Import ListNotations.
Local Open Scope Z_scope.
Definition internal_key k := (21 <=? k) && (k <=? 362181).
Definition within_page (f : Z -> bool) p :=
  match RV.decode p with
  | None => false
  | Some xs => forallb (fun e => f (RV.lhs e)) xs
  end.
Lemma range_sound f ps xs : forallb (within_page f) ps = true ->
  unpack_pages ps = Some xs -> forall j, In j (map RV.lhs xs) -> f j = true.
Proof.
  unfold unpack_pages. revert xs. induction ps as [|p ps IH]; intros xs C E.
  - inversion E; subst; contradiction.
  - apply andb_true_iff in C as [A B]. unfold within_page in A. cbn [fold_right] in E.
    destruct (RV.decode p) as [es|]; [|discriminate].
    destruct (fold_right _ _ ps) as [tail|]; [|discriminate]. inversion E; subst.
    intros j I. rewrite map_app, in_app_iff in I. destruct I as [L|R].
    + apply in_map_iff in L as [e [<- H]]. exact (proj1 (forallb_forall _ _) A e H).
    + exact (IH _ B eq_refl _ R).
Qed.
