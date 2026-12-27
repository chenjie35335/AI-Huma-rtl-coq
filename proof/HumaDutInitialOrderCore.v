From Coq Require Import List ZArith Bool PrimString.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutUnique HumaDutDivChecks.
Import ListNotations.
Module OrderCore.
Import Unique.
Fixpoint check xs t :=
 match xs with
 | []=>Some t
 | e::ys=> if RV.clocked e then check ys t else
   match RV.lhs e with
   | Zpos k => if negb (mem k t) && DivChecks.checks t (RV.rhs e)
               then check ys (add k t) else None
   | _ => None end
 end.
Fixpoint stream (f:list RV.equation->trie->option trie) ps t :=
 match ps with
 | []=> Some t
 | p::qs => match RV.decode p with
            | Some xs => match f xs t with Some u=>stream f qs u|_=>None end
            | _=> None end
 end.
Definition registers xs := insert (filter RV.clocked xs).
Definition audit :=
 match Unique.stream inputs Leaf with
 | None =>false
 | Some u => match stream registers cells u with
  | None =>false
  | Some v => match stream check cells v with
   | None =>false
   | Some w => match unpack_pages outputs with
    | Some (h::tl)=> forallb (fun e=>negb (RV.clocked e)) (h::tl) &&
      match check (tl++[h]) w with Some _=>true|_=>false end
    | _=> false end
   end
  end
 end.
End OrderCore.
From Coq Require Import Uint63.
From Huma Require Import HumaDutInitialOrderTable.
Module OrderSlice.
Import Unique OrderCore.
(* The children of k in Unique.trie have new low-order prefixes k+d, k+2d
   where d is the leading power of two of k. *)
Fixpoint build (depth:nat) (d k limit:Uint63.int) : trie :=
  match depth with
  | O => Leaf
  | S n =>
    if Uint63.ltb k (PrimString.length phases) then
      let d' := Uint63.add d d in
      let l := build n d' (Uint63.add k d) limit in
      let r := build n d' (Uint63.add k d') limit in
      let b := Uint63.ltb (PrimString.get phases k) limit in
      match l,b,r with Leaf,false,Leaf => Leaf | _,_,_ => Fork l b r end
    else Leaf
  end.
Definition tree lim := build 19 1%uint63 1%uint63 (Uint63.add lim 1%uint63).
Definition boot := tree 65%uint63.
Fixpoint same (x y:trie) : bool :=
  match x,y with
  | Leaf,Leaf => true
  | Fork a h b,Fork c i d => Bool.eqb h i && same a c && same b d
  | _,_ => false
  end.
Lemma equal x y : same x y=true -> x=y.
Proof.
  revert y. induction x as [|a A h b B];intros [|c i d];cbn [same];try discriminate;auto.
  rewrite !andb_true_iff, Bool.eqb_true_iff. intros [[-> X] Y].
  now rewrite (A c X), (B d Y).
Qed.
Fixpoint pair ps a b :=
  match ps with
  | [] => Some (a,b)
  | p::tl =>
    match RV.decode p with
    | Some xs =>
      match registers xs a, check xs b with
      | Some x,Some y => pair tl x y
      | _,_ => None
      end
    | None => None
    end
  end.
Definition checked ps a b c d :=
  match pair ps a b with
  | Some (x,y) => same x c && same y d
  | None => false end.
Lemma sound ps a b c d : checked ps a b c d=true ->
  OrderCore.stream registers ps a=Some c /\ OrderCore.stream check ps b=Some d.
Proof.
  unfold checked. revert a b.
  induction ps as [|p tl IH]; intros a b;cbn [pair OrderCore.stream].
  - rewrite andb_true_iff. intros [X Y]. now rewrite (equal a c X), (equal b d Y).
  - destruct (RV.decode p) as [xs|];[|discriminate].
    destruct (registers xs a) as [x|];[|discriminate].
    destruct (check xs b) as [y|];[|discriminate]. apply IH.
Qed.
Lemma append f ps qs t : OrderCore.stream f (ps++qs) t =
  match OrderCore.stream f ps t with Some u => OrderCore.stream f qs u | None => None end.
Proof.
  revert t. induction ps as [|p ps IH];intros t;cbn [app OrderCore.stream];[reflexivity|].
  destruct (RV.decode p) as [xs|];[|reflexivity]. destruct (f xs t);[apply IH|reflexivity].
Qed.
(* Except for the last group, pages contain no registers. Check this
   directly and hence preserve the entire register trie for any start. *)
Fixpoint comb ps b :=
  match ps with
  | [] => Some b
  | p::tl =>
    match RV.decode p with
    | Some xs =>
      match filter RV.clocked xs, check xs b with
      | [],Some y => comb tl y
      | _,_ => None
      end
    | None => None
    end
  end.
Definition comb_checked ps b d :=
  match comb ps b with Some x => same x d | None => false end.
Lemma comb_ok ps a b d : comb_checked ps b d=true ->
  OrderCore.stream registers ps a=Some a /\ OrderCore.stream check ps b=Some d.
Proof.
  unfold comb_checked. revert b.
  induction ps as [|p tl IH];intros b;cbn [comb OrderCore.stream].
  - intro E. now rewrite (equal _ _ E).
  - destruct (RV.decode p) as [xs|];[|discriminate].
    unfold registers at 1. destruct (filter RV.clocked xs);[|discriminate].
    destruct (check xs b) as [y|];[|discriminate]. apply IH.
Qed.
End OrderSlice.
