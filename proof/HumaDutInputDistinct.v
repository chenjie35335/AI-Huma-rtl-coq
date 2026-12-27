From Coq Require Import List ZArith Bool PrimString.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutUnique HumaDutInputRange
  HumaDutInputPage0 HumaDutInputPage1 HumaDutInputPage2 HumaDutInputPage3
  HumaDutInputPage4 HumaDutInputPage5 HumaDutInputPage6 HumaDutInputPage7.
Import ListNotations.

(* The cell IDs occupy a contiguous interval. Unknown-value inputs share
   the outer interval with assertion outputs, so check that part in a trie. *)
Lemma checked_overall : forallb (within_page internal_key) cells = true.
Proof.
  unfold cells. repeat rewrite forallb_app.
  now rewrite range_chunk0, range_chunk1, range_chunk2, range_chunk3,
      range_chunk4, range_chunk5, range_chunk6, range_chunk7.
Qed.
Lemma checked_inputs :
  forallb (within_page (fun k => negb (internal_key k))) inputs = true.
Proof. vm_compute. reflexivity. Qed.
Definition outside_distinct :=
  match Unique.stream inputs Unique.Leaf with
  | Some u => match Unique.stream outputs u with Some _ => true | _ => false end
  | _ => false end.
Lemma checked_outside : outside_distinct = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque inputs outputs cells unpack_pages.
Lemma io_unique ins outs : unpack_pages inputs = Some ins ->
  unpack_pages outputs = Some outs -> NoDup (map RV.lhs (ins ++ outs)).
Proof.
  intros I O. pose proof checked_outside as D. unfold outside_distinct in D.
  rewrite (Unique.stream_ok _ _ I) in D.
  destruct (Unique.insert ins Unique.Leaf) as [u|] eqn:E; [|discriminate].
  rewrite (Unique.stream_ok _ _ O) in D.
  destruct (Unique.insert outs u) as [v|] eqn:F; [|discriminate].
  apply (proj1 (Unique.sound (ins++outs) Unique.Leaf v ltac:(now rewrite Unique.append,E))).
Qed.
Theorem input_disjoint ins rows outs :
  unpack_pages inputs = Some ins -> unpack_pages cells = Some rows ->
  unpack_pages outputs = Some outs ->
  forall k, In k (map RV.lhs ins) -> ~In k (map RV.lhs (rows++outs)).
Proof.
  intros I R O k M. rewrite map_app, in_app_iff. intros [C|Q].
  - pose proof (range_sound _ _ _ checked_overall R k C) as A.
    pose proof (range_sound _ _ _ checked_inputs I k M) as B. change (negb (internal_key k) = true) in B. rewrite A in B. discriminate.
  - pose proof (io_unique _ _ I O) as N. rewrite map_app in N.
    clear -N M Q. revert N M. induction (map RV.lhs ins) as [|x xs IH]; [contradiction|].
    intros D [E|X]; inversion D; subst; [apply H1; apply in_or_app; now right|auto].
Qed.
