From Coq Require Import List Bool PrimString.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobReflect.
Import ListNotations WbRobMask WbRobRest.
Module WbRobCached.
Local Notation net := (row_at cells).
Definition db := list (option (list RV.equation)).
Fixpoint decode (mask:list bool) (ps:list PrimString.string): db :=
  match mask,ps with
  | k::ks,p::pt => (if k then RV.decode p else None)::decode ks pt
  | _,_ => []
  end.
Lemma agrees m ps p es : nth_error (decode m ps) p = Some (Some es) ->
  exists s, nth_error ps p=Some s /\ RV.decode s=Some es.
Proof.
  revert ps p. induction m as [|b bs IH]; intros [|a ps] [|p]; cbn [decode nth_error]; try discriminate.
  - destruct b; [|discriminate]. intro E. inversion E. now exists a.
  - apply IH.
Qed.
Definition cache m : lookup_fn :=
  let c := decode m cells in
  fun p i => match nth_error c p with Some (Some es) => nth_error es i | _=> net p i end.
Lemma cache_ok m p i : cache m p i = net p i.
Proof.
  unfold cache. destruct (nth_error (decode m cells) p) as [[es|]|] eqn:E;try reflexivity.
  destruct (agrees _ _ _ _ E) as (s & A & B). unfold row_at. now rewrite A,B.
Qed.
Lemma valid_restore ps b : valid (cache ps) b -> valid net b.
Proof.
  induction b as [n|n x|l A r B];cbn [valid]; auto.
  - unfold shape. rewrite cache_ok. auto.
  - intros (L & R & U). exact (conj (A L) (conj (B R) U)).
Qed.
Lemma later_restore ps xs l z : later (cache ps) l xs z -> later net l xs z.
Proof.
  revert l. induction xs as [|x xs IH];[auto|]. intros l [P Q]. split;[|exact (IH _ Q)].
  unfold path,four,shape,eqn_at in *. repeat rewrite cache_ok in P. exact P.
Qed.
Lemma restore ps n ts : table (cache ps) n ts -> table net n ts.
Proof.
  revert n. induction ts as [|t us IH];[auto|]. intros n [T U]. split; [|exact (IH _ U)].
  destruct T as (A & B & L & V & R).
  refine (conj A (conj _ (conj (later_restore _ _ _ _ L) (conj (valid_restore _ _ V) _)))).
  - unfold shape in *. rewrite cache_ok in B. exact B.
  - unfold shape,eqn_at in *. repeat rewrite cache_ok in R. exact R.
Qed.
End WbRobCached.
