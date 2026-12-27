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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
Module ExDivZero.
Module M := PositiveMap.
Definition bank p := match nth_error cells p with
 | Some s => match RV.decode s with Some es => es | None => [] end
 | None => [] end.
Definition store := M.t (nat*nat*RV.equation).
Definition get (m:store) k := match k with Z.pos v=>M.find v m | _=>None end.
Definition consistent (m:store) :=
 forall k p n e, get m k=Some (p,n,e) -> row_at cells p n=Some e /\ RV.lhs e=k.
Definition insert p es n (m:store) :=
 match nth_error es (Z.to_nat n) with
 | Some e => match RV.lhs e with Z.pos v=> M.add v (p,Z.to_nat n,e) m | _=>m end
 | _=>m end.
Definition load (s:Z*list Z) (m:store) :=
 let p:=Z.to_nat (fst s) in fold_right (insert p (bank p)) m (snd s).
Definition prepare xs := fold_right load (M.empty _) xs.
Lemma found p n e : nth_error (bank p) n=Some e -> row_at cells p n=Some e.
Proof.
 unfold bank,row_at. destruct (nth_error cells p) as [s|];[destruct (RV.decode s)|];
   try (destruct n;discriminate). trivial.
Qed.
Lemma prepared xs : consistent (prepare xs).
Proof.
 induction xs as [|[p ns] xs IH].
 - intros [|k|] q n e E;try discriminate. unfold prepare in E. cbn [fold_right get] in E.
   rewrite M.gempty in E;discriminate.
 - change (consistent (fold_right (insert (Z.to_nat p) (bank (Z.to_nat p))) (prepare xs) ns)).
   induction ns as [|n ns K];[exact IH|]. cbn [fold_right]. unfold insert at 1.
   destruct (nth_error _ _) as [e|] eqn:E;[|exact K].
   destruct (RV.lhs e) as [|j|] eqn:F;try exact K.
   intros [|k|] q u a A;try discriminate. cbn [get] in A.
   destruct (Pos.eq_dec k j) as [->|N].
   + rewrite M.gss in A. injection A as <- <- <-. exact (conj (found _ _ _ E) F).
   + rewrite M.gso in A by exact N. exact (K (Z.pos k) q u a A).
Qed.
Definition facts := M.t (list Z).
Definition has (f:facts) k i := match k with
 | Z.pos j => match M.find j f with Some xs=>existsb (Z.eqb i) xs|_=>false end
 | _=>false end.
Definition add (f:facts) k i := match k with
 | Z.pos j => M.add j (i::match M.find j f with Some xs=>xs|_=>[] end) f
 | _=>f end.
Definition holds (st:State) f := forall k i, has f k i=true -> Z.testbit (word st k) i=false.
Lemma more st f k i : holds st f -> Z.testbit (word st k) i=false -> holds st (add f k i).
Proof.
 intros H E. destruct k as [|k|];try exact H.
 intros [|m|] j A;try discriminate. cbn [has add] in A.
 destruct (Pos.eq_dec m k) as [->|N].
 - rewrite M.gss in A. cbn [existsb] in A. apply orb_true_iff in A as [A|A].
   + apply Z.eqb_eq in A. now subst.
   + apply H. cbn [has]. destruct (M.find k f);exact A.
 - rewrite M.gso in A by exact N. exact (H (Z.pos m) j A).
Qed.
Definition blank:facts := M.empty _.
Lemma start st:holds st blank.
Proof. intros [|k|] j A;try discriminate. cbn [has] in A. unfold blank in A. rewrite M.gempty in A;discriminate. Qed.
Import ArbBus.
Definition available m t :=
 match get m (key t) with
 | Some (p,n,RV.Eqn _ w _ None _) =>
  Nat.eqb p (Bus.page t) && Nat.eqb n (index t) && (w =? size t)
 | _=>false end.
Definition well m w t :=
 available m t && match offset t with
 | None => size t =? w
 | Some i => (0<=?i) && (i+w<=?size t) && (size t <? 2^32)
 end.
Fixpoint ok m b := match b with
 | Zero w => 0<?w
 | Wire w t => (0<?w) && well m w t
 | Cat x y => ok m x && ok m y && (0<?width x) && (0<?width y) && (width y <? 2^32)
 end.
Lemma proper_ok m w t: consistent m -> well m w t=true -> proper w t.
Proof.
 intros C. unfold well,available. rewrite andb_true_iff. intros [H K].
 destruct (get m _) as [[[p n] [x y b a e]]|] eqn:G;try discriminate.
 destruct a;try discriminate. rewrite !andb_true_iff,!Nat.eqb_eq,Z.eqb_eq in H.
 destruct H as [[-> ->] ->]. destruct (C _ _ _ _ G) as [L E].
 cbn [RV.lhs] in E. subst x. split.
 - unfold located. rewrite L. split;reflexivity.
 - destruct (offset t);rewrite ?andb_true_iff,?Z.eqb_eq,?Z.leb_le,?Z.ltb_lt in K;tauto.
Qed.
Lemma good m b: consistent m -> ok m b=true -> valid b.
Proof.
 intros C. induction b;cbn [ok valid];rewrite ?andb_true_iff,?Z.ltb_lt.
 - trivial.
 - intros [N W]. exact (conj N (proper_ok _ _ _ C W)).
 - tauto.
Qed.
Fixpoint clear f b i := match b with
 | Zero _ => true
 | Wire _ t => has f (key t) (i + match offset t with Some o=>o|_=>0 end)
 | Cat x y => if i <? width y then clear f y i else clear f x (i-width y)
 end.
Lemma clear_ok st f b i: holds st f -> valid b -> 0<=i<width b -> clear f b i=true ->
 Z.testbit (val st b) i=false.
Proof.
 intro H. revert i. induction b as [n|n t|l X r Y];intros i V I E;cbn [clear] in E;cbn [val].
 - apply Z.bits_0.
 - unfold pick. destruct (offset t) as [o|] eqn:A;[|rewrite Z.add_0_r in E;apply H;exact E].
   destruct V as [L [_ W]]. rewrite A in W. cbn [width] in I.
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.mod_pow2_bits_low by lia.
   rewrite <- Z.shiftr_div_pow2,Z.shiftr_spec by lia. apply H;exact E.
 - destruct V as (P & Q & U & T). cbn [width] in I. unfold parts.
   rewrite Z.lor_spec. destruct (i <? width r) eqn:D.
   + apply Z.ltb_lt in D. rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
     exact (Y i Q ltac:(lia) E).
   + apply Z.ltb_ge in D. rewrite Z.shiftl_spec by lia.
     rewrite (Z.mod_pow2_bits_high (val st r)),Z.mod_pow2_bits_low,orb_false_r by lia.
     exact (X (i-width r) P ltac:(lia) E).
Qed.
End ExDivZero.
