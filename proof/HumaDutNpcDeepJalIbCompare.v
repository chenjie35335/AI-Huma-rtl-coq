From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReadRoute HumaDutNpcNextCond.

From Huma Require Import HumaDutWbRobReflect.
Import WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable.
Import NpcDeepJalIbTable.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepJalIbCompare.
Definition pointer i:=nth i [(L 109324 123 527);(L 109330 191 98);(L 109336 358 420);(L 109342 358 430);(L 109348 358 439);(L 109356 358 448);(L 109363 358 457);(L 109373 358 466)] (L 0 0 0).
Definition ext i:=join 6 4 (RV.lit 2 0) (op (rank_key i)).
Definition index st j:=(word st 249999+count st j) mod 64.
Local Definition cvt l:=Result.P (id l) (ReadZero.page l) (idx l).
Definition compare k w n:=if n=?0 then VExprUniOp VUniNot (op k) else
 VExprBinOp VBinEq (op k) (RV.lit w n).
Definition cmp_expr r i:=if Nat.ltb r 64 then compare (pointer i) 6 (Z.of_nat r)
 else compare (rank_key i) 4 (Z.of_nat (r-64)).
Fixpoint check f r xs:=match xs with
 | []=>true
 | c::ys=>drives_b f (cmp c) 1 (cmp_expr r (List.length ys)) && check f r ys end.
Fixpoint checked r xs:=match xs with
 | []=>True
 | c::ys=>drives (cmp c) 1 (cmp_expr r (List.length ys)) /\ checked r ys end.
Definition pages:=[123;128;129;191;193;358;359]%nat.
Local Fixpoint complete f r xs:=match xs with
 | []=>true
 | c::ys=>ResultCheck.drives_b f (cvt (cmp c)) 1 (cmp_expr r (List.length ys)) && complete f r ys end.
Local Definition mask := Eval vm_compute in
 let zs:=map Z.of_nat pages in
 map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O pages))).
Local Definition valid f r :=
 if Nat.eqb r 0 || Nat.eqb r 64 then complete f r (route r) else check f r (route r).
Local Definition added f i:= ResultCheck.drives_b f (cvt (pointer i)) 6
 (VExprBinOp VBinAdd (node 249999) (ext i)).
Local Lemma values:(let f:=ResultCheck.cache mask in
 forallb (added f) (seq 0 8) && forallb (valid f) (seq 0 72))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i:(i<8)%nat -> drives (pointer i) 6 (VExprBinOp VBinAdd (node 249999) (ext i)).
Proof.
 intro I. pose proof values as H. cbv zeta in H. apply andb_prop in H as [A _].
 exact (ResultCheck.drives_ok mask (cvt (pointer i)) 6 _
  (proj1 (forallb_forall _ _) A i (proj2 (in_seq 8 0 i) ltac:(lia)))).
Qed.

Lemma sum d st i : observed d st -> (i<8)%nat ->
 PhysicalPc.holds d st (id (pointer i)) 6 (index st i).
Proof.
 intros H I. destruct (rank _ _ H i I) as [R X].
 assert (Q:ev d st (ext i)=value 6 (count st i)).
 { pose proof (join_value d st 2 4 (RV.lit 2 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl X) as V.
   unfold parts in V. rewrite (Z.mod_small _ _ R) in V. exact V. }
 split;[apply Z.mod_pos_bound;lia|].
 pose proof (proj2 (PhysicalPc.get _ _ H 249999 6 858 456 ltac:(vm_compute;auto))) as Y.
 apply (Frame.compute _ _ H _ _ _ _ _ _ (pins _ I)).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. assert (Y1:ev d st (node 249999)=value 6 (word st 249999)) by exact Y. unfold ev in Y1. rewrite Y1,Q.
 change (value 6 (Z.land (((word st 249999 mod 64+count st i mod 64) mod 64) mod 64) (Z.ones 6))
          = value 6 ((word st 249999+count st i) mod 64)).
 rewrite Z.land_ones, !Z.mod_mod by lia. now rewrite <- Z.add_mod by lia.
Qed.
Local Lemma same_checks r xs :
 check (WbRobMask.cache pages) r xs=check (ResultCheck.cache mask) r xs.
Proof.
 induction xs;cbn [check];[reflexivity|]. rewrite IHxs.
 unfold drives_b. now rewrite WbRobMask.cache_ok,ResultCheck.cache_ok.
Qed.
Lemma cert:(let f:=WbRobMask.cache pages in forallb (fun r=> Nat.eqb r 0 || Nat.eqb r 64 || check f r (route r)) (seq 0 72))=true.
Proof.
 pose proof values as H. cbv zeta in *. apply andb_prop in H as [_ A].
 rewrite forallb_forall in *. intros r R. specialize (A r R). unfold valid in A.
 destruct (Nat.eqb r 0 || Nat.eqb r 64);[reflexivity|]. rewrite same_checks. exact A.
Qed.
Definition destination st r j:=if Nat.ltb r 64 then index st j else count st j.
Definition target r:=if Nat.ltb r 64 then Z.of_nat r else Z.of_nat (r-64).
Lemma checked_all r:(r<72)%nat -> checked r (route r).
Proof.
 intro R. pose proof values as H. cbv zeta in H. apply andb_prop in H as [_ A].
 pose proof (proj1 (forallb_forall _ _) A _ (proj2 (in_seq 72 0 r) ltac:(lia))) as V.
 unfold valid in V. destruct (Nat.eqb r 0 || Nat.eqb r 64).
 - revert V. generalize (route r). induction l as [|c l IH];cbn [checked complete];[auto|].
   intro C. apply andb_prop in C as [D E]. exact (conj (ResultCheck.drives_ok _ _ _ _ D) (IH E)).
 - rewrite <-same_checks in V. revert V. generalize (route r).
   induction l as [|c l IH];cbn [checked check];[auto|]. intro C. apply andb_prop in C as [D E].
   apply drives_ok in D. unfold WbRobMask.eqn_at in D. rewrite WbRobMask.cache_ok in D.
   exact (conj D (IH E)).
Qed.
Lemma decoded d st l k w n x : observed d st -> 0<=n<2^w ->
 drives l 1 (compare k w n) -> PhysicalPc.holds d st (id k) w x ->
 flag st (id l)=(x=?n).
Proof.
 intros H B. unfold compare. destruct (n=?0) eqn:F;intros T V.
 - apply Z.eqb_eq in F. subst n. exact (ReadRoute.bit_value _ _ _ _ (NpcNextCond.iszero _ _ H _ _ _ _ _ _ T V)).
 - exact (ReadRoute.bit_value _ _ _ _ (NpcNextCond.equal _ _ H _ _ _ _ _ _ _ T B V)).
Qed.
Lemma matched d st r j l:observed d st -> (r<72)%nat -> (j<8)%nat ->
 drives l 1 (cmp_expr r j) -> flag st (id l)=true ->
 destination st r j=target r.
Proof.
 intros H R J. unfold cmp_expr,destination,target. destruct (Nat.ltb r 64) eqn:B;intros X Y.
 - apply Nat.ltb_lt in B. apply Z.eqb_eq. rewrite <-Y. symmetry. exact (decoded d st l (pointer j) 6 (Z.of_nat r) _ H ltac:(lia) X (sum _ _ _ H J)).
 - apply Z.eqb_eq. rewrite <-Y. symmetry. exact (decoded d st l (rank_key j) 4 (Z.of_nat (r-64)) _ H ltac:(lia) X (rank _ _ H _ J)).
Qed.
End NpcDeepJalIbCompare.
