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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutStqWrite HumaDutStqPack HumaDutMatchDiagTrace
  HumaDutMatchFtqLogic HumaDutLoadCore.
Import MatchTree.
Module MatchExtract.
(* Decode only the cell pages which feed the concatenation tree.
   Check that every tap names a declared wire with the stated width. *)
Definition table := list (nat*list RV.equation).
Definition pages (ps:list nat) : table := map (fun p => (p,StqPack.bank p)) ps.
Fixpoint get (rs:table) p n :=
  match rs with
  | [] => None
  | (q,xs)::tl => if Nat.eqb p q then nth_error xs n else get tl p n
  end.
Lemma lookup ps p n e : get (pages ps) p n=Some e -> row_at cells p n=Some e.
Proof.
  induction ps as [|q ps IH];[discriminate|]. cbn [pages map get]. destruct (Nat.eqb p q) eqn:E.
  - apply Nat.eqb_eq in E. subst q. unfold StqPack.bank,row_at. destruct (nth_error cells p) as [s|];
      [destruct (RV.decode s)|];try tauto;destruct n;discriminate.
  - exact IH.
Qed.
Definition tap_ok rs w t :=
  match get rs (Bus.page t) (Bus.index t) with
  | Some (RV.Eqn k u _ None _) =>
    (k =? key t) && (u =? size t) &&
    match offset t with None=>size t =? w
    | Some o=>(0 <=? o) && (o+w <=? size t) && (size t <? 2^32) end
  | _ => false end.
Lemma valid ps w t : tap_ok (pages ps) w t=true -> proper w t.
Proof.
  unfold tap_ok,proper,located.
  destruct (get _ _ _) as [[k u c a e]|] eqn:E;[|discriminate]. destruct a;[discriminate|].
  rewrite (lookup _ _ _ _ E). destruct (offset t);rewrite !andb_true_iff,!Z.eqb_eq,?Z.leb_le,?Z.ltb_lt;tauto.
Qed.
Fixpoint ok rs tr :=
  match tr with
  | Field w t => (0 <? w) && tap_ok rs w t
  | Zero w => 0 <? w
  | Cat a b => ok rs a && ok rs b && (width_of_tree b <? 2^32)
  end.
Lemma checked ps tr : ok (pages ps) tr=true -> well tr.
Proof.
  induction tr;cbn [ok well];rewrite ?andb_true_iff,?Z.ltb_lt;[intros [W T];exact (conj W (valid _ _ _ T))|tauto|tauto].
Qed.
Definition cut := StqWrite.cut.
Lemma nested x a b o n : 0<=a -> 0<=o -> 0<n -> o+n<=b ->
  cut (bitSlice x a (a+b)) o n = cut x (a+o) n.
Proof.
  intros A O N B. unfold cut,StqWrite.cut. apply Z.bits_inj. intro i.
  rewrite !MatchDiagTrace.slice_bits by lia.
  destruct ((i <? 0) || (n <=? i)) eqn:E;[reflexivity|].
  rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E.
  rewrite (proj2 (Z.ltb_ge (i+o) 0) ltac:(lia)),(proj2 (Z.leb_gt b (i+o)) ltac:(lia)).
  cbn [orb]. f_equal. lia.
Qed.
Fixpoint seek tr o n :=
  match tr with
  | Field w t => if o+n <=? w then
      Some (key t,(match offset t with None=>0|Some a=>a end)+o) else None
  | Zero _ => None
  | Cat a b => if o+n <=? width_of_tree b then seek b o n
       else if width_of_tree b <=? o then seek a (o-width_of_tree b) n else None
  end.
Lemma extract st tr o n k p : well tr -> 0<=o -> 0<n -> o+n<=width_of_tree tr ->
  seek tr o n=Some (k,p) -> cut (contents st tr) o n = cut (word st k) p n.
Proof.
  revert o. induction tr as [w t|w|a A b B];intros o T O N R E;cbn [seek well width_of_tree contents] in *.
  - rewrite (proj2 (Z.leb_le _ _) R) in E. unfold pick. destruct T as [W [L T]].
    destruct (offset t) as [h|];inversion E;subst;[apply nested;lia|reflexivity].
  - discriminate.
  - destruct T as [X [Y _]]. pose proof (positive _ X). pose proof (positive _ Y).
    destruct (o+n <=? width_of_tree b) eqn:F.
    + apply Z.leb_le in F. unfold cut at 1. rewrite StqWrite.cut_split by lia.
      rewrite (proj2 (Z.ltb_lt o (width_of_tree b)) ltac:(lia)). now apply B.
    + destruct (width_of_tree b <=? o) eqn:G;[|discriminate]. apply Z.leb_le in G.
      unfold cut at 1. rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_ge _ _) G).
      apply A;try assumption;lia.
Qed.
Lemma full d st tr o n k :
  observed d st -> well tr -> 0<=o -> 0<n -> o+n<=width_of_tree tr ->
  seek tr o n=Some (k,0) -> 0<=word st k<2^n ->
  cut (contents st tr) o n = word st k.
Proof.
  intros _ T O N R E B. rewrite (extract st _ _ _ _ _ T O N R E).
  unfold cut. rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ B).
Qed.
End MatchExtract.
