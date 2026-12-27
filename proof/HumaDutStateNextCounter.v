From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutDestTrace HumaDutReclaim HumaDutRobDoneTally HumaDutRobDoneBase
 HumaDutMatchExtract HumaDutExLoadAgCheck HumaDutStq HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStateNextCount HumaDutMatchTree HumaDutStqWrite HumaDutPrfPort HumaDutReadZero.
Module StateNextCounter.
Import Frame NativeStore Select Bus ReadZero MatchTree MatchExtract.
Definition tap k := Tap k 3 None (if k <? 256082 then 862 else 863) (if k <? 256082 then Z.to_nat (k-254732)
 else Z.to_nat (k-256082)).
Fixpoint recover (e:RV.expr) : tree :=
  match e with
  | VExprId k => Field 3 (tap k)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (recover l) (recover r)
  | _ => Zero 0 end.
Definition array := Eval vm_compute in
  match row_at cells 225 3 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) =>
    recover e
  | _ => Zero 0 end.
Lemma layout : well array.
Proof. apply (checked [862%nat;863%nat]);vm_compute;reflexivity. Qed.
Lemma width : width_of_tree array=384.
Proof. reflexivity. Qed.
Definition slot j := match seek array (j*3) 3 with Some (k,_)=>k | None=>0 end.
Definition store := Eval vm_compute in map (fun j => slot (Z.of_nat j)) (seq 0 128).
Definition entry j := nth (Z.to_nat j) store 0.
Definition cell j := tap (entry j).
Definition valid_cell rs n :=
  let j:=Z.of_nat n in
  match seek array (j*3) 3 with
  | Some (k,0) => (k =? entry j) && tap_ok rs 3 (cell j)
  | _ => false end.
Lemma certificate : forallb (valid_cell (pages [862%nat;863%nat])) (seq 0 128) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fields j : 0<=j<128 -> seek array (j*3) 3=Some (entry j,0) /\ proper 3 (cell j).
Proof.
  intros B.
  pose proof (proj1 (forallb_forall _ _) certificate (Z.to_nat j) ltac:(apply in_seq;lia)) as V.
  unfold valid_cell in V. rewrite Z2Nat.id in V by lia.
  destruct (seek array (j*3) 3) as [[k [|h|h]]|];try discriminate.
  rewrite andb_true_iff,Z.eqb_eq in V. destruct V as [-> T].
  exact (conj eq_refl (valid _ _ _ T)).
Qed.
Definition data st j := word st (entry j).
Lemma read d st j : observed d st -> 0<=j<128 ->
  cut (contents st array) (j*3) 3 = data st j.
Proof.
  intros H B. destruct (fields _ B) as [S P].
  refine (full d st array (j*3) 3 (entry j) H layout ltac:(lia) ltac:(lia) _ S _).
  - rewrite width. lia.
  - exact (proj1 (good_tap d st H 3 _ ltac:(lia) P)).
Qed.
Definition port k := VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (low k 7) (RV.num 3)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma shift k q :
  good d st 7 (low k 7) q ->
  ev d st (RV.resize 3 (port k)) = value 3 (data st q).
Proof.
  intros [Q L]. pose proof (evaluate _ _ _ H layout) as A.
  rewrite width in A. destruct A as [B A].
  rewrite <- (read d st q H Q).
  unfold ev,RV.resize,RV.cast,port in *. cbn [evalExpr sfbits]. rewrite A,L.
  change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (contents st array mod 2^384)
      (((q mod 2^7)*3) mod 2^32) mod 2^3) 3 false)
    (Build_SZ (2^3-1) 3 false))) =
    value 3 (MatchExtract.cut (contents st array) (q*3) 3)).
  rewrite (Z.mod_small _ _ Q),(Z.mod_small (q*3) (2^32) ltac:(lia)),(Z.mod_small _ _ B).
  rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia).
  unfold MatchExtract.cut,StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
  rewrite Z.shiftr_div_pow2 by lia. replace (q*3+3-q*3) with 3 by lia. reflexivity.
Qed.
End Run.
End StateNextCounter.
