(* Stream pages into a binary trie, so large RTL expressions are discarded
   before the next decode. Fail on duplicate targets, including FF writes. *)
From Coq Require Import List ZArith Bool PrimString.
From HumaDut Require Import HumaCircuit HumaRTLIL.
Import ListNotations.
Module Unique.
Inductive trie := Leaf | Fork (a : trie) (here : bool) (b : trie).
Definition parts t := match t with Leaf => (Leaf,false,Leaf) | Fork a h b => (a,h,b) end.
Fixpoint mem k t :=
  let '(a,h,b) := parts t in
  match k with xH => h | xO i => mem i a | xI i => mem i b end.
Fixpoint add k t :=
  let '(a,h,b) := parts t in
  match k with
  | xH => Fork a true b
  | xI i => Fork a h (add i b)
  | xO i => Fork (add i a) h b
  end.
Lemma present k t : mem k (add k t) = true.
Proof. revert t. induction k; intros []; cbn; auto. Qed.
Lemma keep k j t : mem j t = true -> mem j (add k t) = true.
Proof. revert j t. induction k; intros [] []; cbn; auto. Qed.
Fixpoint insert xs t :=
  match xs with
  | [] => Some t
  | e::rest =>
    match RV.lhs e with
    | Zpos k => if mem k t then None else insert rest (add k t)
    | _ => None end
  end.
Lemma sound xs t out : insert xs t = Some out ->
  NoDup (map RV.lhs xs) /\
  forall j, mem j t = true -> ~ In (Zpos j) (map RV.lhs xs).
Proof.
  revert t. induction xs as [|x xs IH]; intros t E.
  - split; [constructor|intros j H []].
  - cbn [insert] in E. destruct (RV.lhs x) as [|k|] eqn:K; try discriminate.
    destruct (mem k t) eqn:M; [discriminate|].
    destruct (IH _ E) as [D A]. cbn [map]. rewrite K. split.
    + constructor; [exact (A _ (present _ _))|assumption].
    + intros j P [Q|Q]; [inversion Q; congruence|exact (A _ (keep _ _ _ P) Q)].
Qed.
Fixpoint stream ps t :=
  match ps with
  | [] => Some t
  | p::ps =>
    match RV.decode p with
    | Some xs => match insert xs t with Some u => stream ps u | _ => None end
    | _ => None end
  end.
Lemma append xs ys t :
  insert (xs++ys) t =
    match insert xs t with Some u => insert ys u | _ => None end.
Proof.
  revert t. induction xs as [|x xs IH]; intro t; [reflexivity|].
  cbn [app insert]. destruct (RV.lhs x) as [|k|]; try reflexivity.
  destruct (mem k t); auto.
Qed.
Lemma stream_ok ps xs : unpack_pages ps = Some xs ->
  forall t, stream ps t = insert xs t.
Proof.
  unfold unpack_pages. revert xs. induction ps as [|p ps IH]; intros xs E t.
  - inversion E; reflexivity.
  - cbn [fold_right] in E. cbn [stream].
    destruct (RV.decode p) as [es|]; [|discriminate].
    destruct (fold_right _ _ ps) as [ys|]; [|discriminate].
    inversion E; subst. rewrite append. destruct (insert es t); [now apply IH|reflexivity].
Qed.
End Unique.

Definition distinct :=
  match Unique.stream cells Unique.Leaf with
  | Some u => match Unique.stream outputs u with Some _ => true | _ => false end
  | _ => false end.
Lemma distinct_check : distinct = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque cells outputs unpack_pages.
Theorem dut_unique rows outs : unpack_pages cells = Some rows ->
  unpack_pages outputs = Some outs -> NoDup (map RV.lhs (rows ++ outs)).
Proof.
  intros R O. pose proof distinct_check as D. unfold distinct in D.
  rewrite (Unique.stream_ok _ _ R) in D.
  destruct (Unique.insert rows Unique.Leaf) as [u|] eqn:E; [|discriminate].
  rewrite (Unique.stream_ok _ _ O) in D.
  destruct (Unique.insert outs u) as [v|] eqn:F; [|discriminate].
  apply (proj1 (Unique.sound (rows++outs) Unique.Leaf v ltac:(now rewrite Unique.append,E))).
Qed.
Print Assumptions dut_unique.
