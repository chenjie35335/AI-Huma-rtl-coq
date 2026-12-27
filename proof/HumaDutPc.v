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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots HumaDutSlotsBank0 HumaDutPack.
Import Frame NativeStore Bus.
Module PhysicalPc.
Definition branch b (x y:Z) := if b =? 0 then y else x.
Definition base tv := tv / 4 * 4.
Definition result st i :=
  let p := source st i pc in
  branch (word st 208728) (word st 224391)
  (branch (word st 99521) (base (word st 99489))
    (branch (word st 209125)
      (branch (word st 98991) (word st 74271) ((p+4) mod 2^32)) p)).
Section Run.
Variables (d st : State).
Hypothesis H : observed d st.
Definition holds k w x := 0 <= x < 2^w /\ rd d st k = value w x.
Lemma get k w p n : located p n k w -> holds k w (word st k).
Proof.
  intro L. destruct (typed _ _ H _ _ _ _ L) as [E [x [B X]]].
  unfold holds,word. rewrite E,X. exact (conj B eq_refl).
Qed.
Lemma mux k p n g t f b x y :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) (node t) (node f))) ->
  holds g 1 b -> holds t 32 x -> holds f 32 y -> holds k 32 (branch b x y).
Proof.
  intros L [B G] [X T] [Y F]. change (0 <= b < 2) in B.
  assert (K : 0 <= branch b x y < 2^32) by (unfold branch;destruct (b =? 0);assumption).
  split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ L).
  apply Pack.resize_same; [lia|exact K|].
  unfold ev,node. cbn [evalExpr]. unfold rd in G,T,F. rewrite G,T,F.
  assert (b=0 \/ b=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma add4 x : holds 104617 32 x -> holds 230705 32 ((x + 4) mod 2^32).
Proof.
  intros [X R]. split; [apply Z.mod_pos_bound;lia|].
  apply (compute _ _ H 230705 32 109 846 (VExprBinOp VBinAdd (node 104617) (RV.lit 32 4)) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. rewrite R.
  change (value 32 (Z.land (((x mod 2^32+4) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 ((x+4) mod 2^32)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Definition aligned := join 32 2
  (VExprPriSelectConstRange (node 99489) (RV.num 31) (RV.num 2)) (RV.lit 2 0).
Lemma align x : holds 99489 32 x -> ev d st aligned = value 32 (base x) /\ 0 <= base x < 2^32.
Proof.
  intros [X R].
  change (0 <= x < 4294967296) in X.
  pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
  assert (B : 0 <= x/4 < 1073741824) by lia.
  assert (A : 0 <= base x < 4294967296) by (unfold base;lia).
  change (0 <= x < 2^32) in X. change (0 <= x/4 < 2^30) in B. change (0 <= base x < 2^32) in A.
  split;[|assumption].
  unfold ev,aligned,join,node,RV.cast,RV.num. cbn [evalExpr]. unfold rd in R. rewrite R.
  change (value 32 (Z.lor ((Z.shiftl (((bitSlice (x mod 2^32) 2 32) mod 2^30) mod 2^32) 2) mod 2^32 mod 2^32) 0)
    = value 32 (base x)).
  rewrite Z.mod_mod by lia. rewrite Z.lor_0_r, (Z.mod_small _ _ X), bitSlice_alt by lia. unfold bitSlice'.
  change (value 32 (Z.shiftl ((((x/4) mod 2^30) mod 2^30) mod 2^32) 2 mod 2^32) = value 32 (base x)).
  rewrite !Z.mod_mod, (Z.mod_small _ _ B), (Z.mod_small (x/4) (2^32) ltac:(lia)), Z.shiftl_mul_pow2 by lia.
  change (0 <= x/4*2^2 < 2^32) in A. now rewrite (Z.mod_small _ _ A).
Qed.
Lemma trap b tv y :
  holds 99521 1 b -> holds 99489 32 tv -> holds 99234 32 y ->
  holds 99519 32 (branch b (base tv) y).
Proof.
  intros [B G] T [Y F]. destruct (align _ T) as [D X].
  assert (K : 0 <= branch b (base tv) y < 2^32) by (unfold branch;destruct (b =? 0);assumption).
  split; [exact K|].
  apply (compute _ _ H 99519 32 836 200 (VExprCond (node 99521) aligned (node 99234)) _
    ltac:(vm_compute;reflexivity)).
  apply Pack.resize_same; [lia|exact K|].
  unfold ev,node. cbn [evalExpr]. unfold rd in G,F. unfold ev in D. rewrite G,D,F.
  change (0<=b<2) in B. assert (b=0 \/ b=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma reference i : PhysicalGuard.active st -> selected st i pc ->
  holds 100238 32 (result st i).
Proof.
  intros [V _] S.
  assert (P : holds 104617 32 (source st i pc)) by
    exact (conj (proj1 S) (read_at _ _ H 104617 32 105 115 _ ltac:(vm_compute;auto) S)).
  assert (A : holds 104581 1 1) by
    exact (conj (proj1 V) (read_at _ _ H 104581 1 105 113 _ ltac:(vm_compute;auto) V)).
  pose proof (mux 98992 833 199 98991 74271 230705 _ _ _ ltac:(vm_compute;reflexivity)
    (get 98991 1 833 89 ltac:(vm_compute;auto)) (get 74271 32 831 428 ltac:(vm_compute;auto)) (add4 _ P)) as U.
  pose proof (mux 99234 833 306 209125 98992 104617 _ _ _ ltac:(vm_compute;reflexivity)
    (get 209125 1 191 81 ltac:(vm_compute;auto)) U P) as F.
  pose proof (trap _ _ _ (get 99521 1 831 429 ltac:(vm_compute;auto))
    (get 99489 32 835 682 ltac:(vm_compute;auto)) F) as T.
  pose proof (mux 99837 836 697 104581 99519 104617 _ _ _ ltac:(vm_compute;reflexivity) A T P) as Z.
  exact (mux 100238 837 286 208728 224391 99837 _ _ _ ltac:(vm_compute;reflexivity)
    (get 208728 1 160 14 ltac:(vm_compute;auto)) (get 224391 32 163 182 ltac:(vm_compute;auto)) Z).
Qed.
End Run.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in let i := Slots.slot (env k) in
  (PhysicalGuard.active st -> source st i nextpc = result st i) ->
  Forall (DutTrace.guarded st) (nth 24 checker_ports []).
Proof.
  intros L st i C. apply Forall_forall. intros p P B.
  assert (T : In p (List.concat checker_ports)).
  { apply in_concat. exists (nth 24 checker_ports []). split; [apply nth_In;change (24<71)%nat;lia|exact P]. }
  pose proof (proj1 (Forall_forall _ _) (PhysicalGuard.on_trace _ _ _ _ L) p T B) as A.
  assert (K : Forall (DutTrace.guarded st) (nth 24 checker_ports [])).
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    destruct (Slots.on_trace _ _ _ _ L) as [_ S].
    pose proof (proj2 (reference _ _ H _ A (S _ pc_checked))) as R.
    pose proof (read_at _ _ H 104644 32 105 116 _ ltac:(vm_compute;auto) (S _ nextpc_checked)) as D.
    change (rd d st 104644 = value 32 (source st i nextpc)) in D.
    rewrite (C A) in D. apply (pass _ _ H 24 ltac:(lia)). intro.
    exists (bits 32 (result st i)), (bits 32 (result st i)). exact (conj D (conj R eq_refl)).
  - exact (proj1 (Forall_forall _ _) K p P B).
Qed.
End PhysicalPc.
Print Assumptions PhysicalPc.on_trace.
