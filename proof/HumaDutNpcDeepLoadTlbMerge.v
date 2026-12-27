From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbRows.
Module NpcDeepLoadTlbMerge.
Import ArbBus NpcBankCheck NpcDeepLoadTlbOne NpcDeepLoadTlbRows Select.
Definition encoded i:=nth i [90489;91036;91582;92110] 0.
Section Read.
Variable d st:State.
Hypothesis H:observed d st.
Variable i:nat.
Hypothesis I:(i<4)%nat.
Let f:=ResultCheck.cache dbmask.
Lemma mask_value q:ArbBus.valid (repeated i q) ->
 val st (repeated i q)=if chosen st i q then Z.ones 29 else 0.
Proof.
 intro R. assert (T:proper 1 (ReadZero.t (out i) 64 q)) by exact (proj2 (proj1 (proj1 (proj1 R)))).
 pose proof (proj1 (good_tap _ _ H 1 _ ltac:(lia) T)) as V.
 unfold repeated,chosen. cbn [val]. change (0<=pick st 1 (ReadZero.t (out i) 64 q)<2) in V.
 destruct (Z.eq_dec (pick st 1 (ReadZero.t (out i) 64 q)) 1) as [E|E].
 - rewrite E. reflexivity.
 - assert (X:pick st 1 (ReadZero.t (out i) 64 q)=0) by lia. rewrite X. reflexivity.
Qed.
Lemma part q a:busb f (pack q)=true -> busb f (repeated i q)=true -> drive f a 29 (leaf i q)=true ->
 good d st 29 (op a) (if chosen st i q then val st (pack q) else 0).
Proof.
 intros U V D. pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ U)) as A.
 pose proof (ArbBus.evaluate _ _ _ H (bus_ok _ _ V)) as B.
 change (good d st 29 (expr (pack q)) (val st (pack q))) in A.
 change (good d st 29 (expr (repeated i q)) (val st (repeated i q))) in B.
 rewrite (mask_value _ (bus_ok _ _ V)) in B.
 pose proof (MatchFtqBus.wiring _ _ H _ _ _ _ _ _ (drive_ok _ _ _ _ D) ltac:(lia)
    (MatchFtqBus.clear_bits _ _ 29 ltac:(lia) _ _ _ _ A B)) as W.
 destruct (chosen st i q).
 - rewrite Z.land_ones, Z.mod_small in W by (try exact (proj1 A);lia). exact W.
 - rewrite Z.land_0_r in W. exact W.
Qed.
Variable q:Z.
Hypothesis Q:0<=q<64.
Hypothesis C:chosen st i q=true.
Lemma only p:0<=p<64 -> chosen st i p=(q=?p).
Proof.
 intro P. destruct (Z.lt_trichotomy p q) as [A|[->|A]].
 - rewrite (least d st i p q H I ltac:(lia) (proj2 Q) C). symmetry. apply Z.eqb_neq;lia.
 - now rewrite Z.eqb_refl.
 - rewrite (proj2 (Z.eqb_neq q p) ltac:(lia)). destruct (chosen st i p) eqn:G;[|reflexivity].
   rewrite (least _ _ i q p H I ltac:(lia) (proj2 P) G) in C. discriminate.
Qed.
Lemma combine xs a: (List.length xs<64)%nat -> check f i (a::xs)=true ->
 good d st 29 (op (sum a)) (if q<=?Z.of_nat (List.length xs) then val st (pack q) else 0).
Proof.
 revert a. induction xs as [|b xs IH];intros a N E.
 - cbn [check] in E. rewrite !andb_true_iff,Z.eqb_eq in E. destruct E as [[[U V] D] R].
   unfold op. rewrite R. pose proof (part 0 _ U V D) as Y. rewrite (only 0 ltac:(lia)) in Y.
   change (Z.of_nat (@List.length row [])) with 0 in *.
   destruct (Z.eq_dec q 0) as [->|X];[exact Y|].
   rewrite (proj2 (Z.leb_gt q 0) ltac:(lia)). rewrite (proj2 (Z.eqb_neq _ _) X) in Y;exact Y.
 - unfold check at 1 in E;fold check in E.
   apply andb_prop in E as [E R]. apply andb_prop in E as [E D]. apply andb_prop in E as [U V]. apply andb_prop in R as [W T].
   pose proof (part (Z.of_nat(List.length (b::xs))) _ U V D) as Y. rewrite (only (Z.of_nat (List.length (b::xs))) ltac:(lia)) in Y.
   pose proof (MatchFtqBus.wiring _ _ H _ _ _ _ _ _ (drive_ok _ _ _ _ W) ltac:(lia)
     (MatchFtqBus.set_bits _ _ 29 ltac:(lia) _ _ _ _ (IH b ltac:(cbn in N;lia) T) Y)) as Z0.
   destruct (Z.eq_dec q (Z.of_nat (List.length (b::xs)))) as [X|X].
   + rewrite X,Z.leb_refl. rewrite X,Z.eqb_refl in Z0. rewrite (proj2 (Z.leb_gt (Z.of_nat(List.length(b::xs))) (Z.of_nat (List.length xs))) ltac:(cbn [List.length];lia)),Z.lor_0_l in Z0. exact Z0.
   + rewrite (proj2 (Z.eqb_neq _ _) X),Z.lor_0_r in Z0.
     replace (q<=?Z.of_nat(List.length (b::xs))) with (q<=?Z.of_nat(List.length xs));[exact Z0|].
     cbn [List.length] in X|-*. apply Bool.eq_true_iff_eq. rewrite !Z.leb_le;lia.
Qed.

Theorem read:word st (encoded i)=val st (pack q).
Proof.
 assert (X:exists a xs,ways i=a::xs /\ List.length xs=63%nat /\ id(sum a)=encoded i).
 { revert I;clear C;destruct i as [|[|[|[|n]]]];intro;try lia. all:eexists _,_;split;[reflexivity|split;reflexivity]. }
 destruct X as (a&xs&D&N&U).
 pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 4 0 i) ltac:(lia))) as A.
 unfold run in A. rewrite D in A. pose proof (combine xs a ltac:(lia) A) as V.
 rewrite (proj2 (Z.leb_le q (Z.of_nat (List.length xs))) ltac:(lia)) in V.
 rewrite <- U. exact (MatchFtqBus.same _ _ _ _ _ V).
Qed.
End Read.
Definition packed_ok f n:=busb f (pack (Z.of_nat n)).
Lemma fields d st i q:observed d st -> (i<4)%nat -> 0<=q<64 -> chosen st i q=true ->
 bitSlice (word st (encoded i)) 28 29=word st (tag q) /\
 bitSlice (word st (encoded i)) 8 28=word st (tag q+2).
Proof.
 intros H I Q C. rewrite (read _ _ H _ I _ Q C).
 assert (T:ArbBus.valid (pack q)).
 { assert (A:forallb (packed_ok (ResultCheck.cache dbmask)) (seq 0 64)=true)
     by (vm_compute;reflexivity).
   apply forallb_forall with (x:=Z.to_nat q) in A;[|apply in_seq;lia].
   unfold packed_ok in A. rewrite Z2Nat.id in A by lia. exact (bus_ok _ _ A). }
 split.
 - exact (ArbBus.slice _ _ _ 28 1 (Some (Tap (tag q) 1 None (ReadZero.page (cell_ (tag q))) (idx (cell_ (tag q)))))
      H T ltac:(lia) ltac:(lia) ltac:(change (28+1<=29);lia) eq_refl).
 - exact (ArbBus.slice _ _ _ 8 20 (Some (Tap (tag q+2) 20 None (ReadZero.page (cell_ (tag q+2))) (idx (cell_ (tag q+2)))))
      H T ltac:(lia) ltac:(lia) ltac:(change (8+20<=29);lia) eq_refl).
Qed.
End NpcDeepLoadTlbMerge.
