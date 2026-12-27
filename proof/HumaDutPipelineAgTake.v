From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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
Import Bus ReadZero Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqLayout.

From Huma Require Import HumaDutNpcDeepLdIqCurrent HumaDutExLoadBits.
Module PipelineAgTake.
Import ReadZero NpcDeepLdIqCurrent NpcDeepLdIqOneHot ExLoadBits.
Section View.
Variables d st : State.
Hypothesis H:observed d st.
Definition selected l i:=test (word st (id (out l))) (Z.of_nat i).
Lemma taken l i: (l<4)%nat -> (i<64)%nat ->
 pick st 1 (NpcDeepLdIqLayout.take l i)=1 ->
 selected l i=true /\ test (word st (id (NpcDeepLdIqCurrent.mask l))) (Z.of_nat i)=true.
Proof.
 intros L0 I T. apply Z.eqb_eq in T.
 set (n:=l).
 change ((bitSlice (word st (id (NpcDeepLdIqOneHot.out n))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in T.
 unfold n in T. rewrite Reclaim.extract in T by lia. split;[exact T|]. rewrite (NpcDeepLdIqOneHot.data _ _ _ H L0),Z.land_spec in T by lia.
 apply andb_true_iff in T as [T _].

 destruct (row_mask l L0) as [P V].
 pose proof (drive d st H _ 64 _ _ ltac:(lia) V
   (conjunction d st 64 _ _ _ _
   (from_good d st 64 (node 22154) _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ wiring_ready)))
   (from_good d st 64 (op (NpcDeepLdIqCurrent.mask l)) _ (PhysicalPc.get _ _ H _ _ _ _ P))) (Z.of_nat i) ltac:(lia)) as R.
 unfold test in R. rewrite R in T. exact (proj2 (proj1 (andb_true_iff _ _) T)).
Qed.
Definition prior l:=nth l [L 22146 204 9;L 22131 173 13;L 22115 139 12] (L 0 0 0).
Definition above l:=match l with S(S O)=>RV.lit 64 0|_=>op (prior (S l)) end.
Lemma routes l:(l<3)%nat ->
 drives (prior l) 64 (either (above l) (op (out (S l)))) /\
 drives (NpcDeepLdIqCurrent.mask l) 64 (invert (RV.resize 64 (op (prior l)))) /\
 atwidth (out (S l)) 64.
Proof. intro L0. do 3 (destruct l;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition seen_bit l i:=test (word st (id (prior l))) (Z.of_nat i).
Lemma before l i:(l<3)%nat -> (i<64)%nat ->
 seen_bit l i=((match l with S(S O)=>false|_=>seen_bit (S l) i end)||selected (S l) i).
Proof.
 intros L0 I. destruct (routes _ L0) as [D [F P]].
 assert (A:Select.good d st 64 (above l) (match l with S(S O)=>0|_=>word st (id (prior (S l))) end)).
 { destruct l as [|[|[|l]]];try lia;[exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (routes 1%nat ltac:(lia)))))|exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (routes 2%nat ltac:(lia)))))|split;[lia|reflexivity]]. }
 pose proof (drive d st H _ 64 _ _ ltac:(lia) D (disjunction d st 64 _ _ _ _
   (from_good d st _ _ _ A) (from_good d st 64 (op (out (S l))) _ (PhysicalPc.get _ _ H _ _ _ _ P))) (Z.of_nat i) ltac:(lia)) as R.
 unfold seen_bit,selected. rewrite R. destruct l as [|[|[|l]]];try lia;try reflexivity. unfold test. rewrite Z.bits_0. reflexivity.
Qed.
Lemma exclude l i:(l<3)%nat -> (i<64)%nat ->
 test (word st (id (NpcDeepLdIqCurrent.mask l))) (Z.of_nat i)=true -> seen_bit l i=false.
Proof.
 intros L0 I. destruct (routes _ L0) as [D [F P]].
 rewrite (drive d st H _ 64 _ _ ltac:(lia) F (inverted d st _ _ _ (sized d st 64 _ _ ltac:(lia)
   (from_good d st 64 (op (prior l)) _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))))) (Z.of_nat i) ltac:(lia)).
 exact (proj1 (negb_true_iff _)).
Qed.
Lemma different l r i:(l<r<4)%nat -> (i<64)%nat ->
 pick st 1 (NpcDeepLdIqLayout.take l i)=1 -> pick st 1 (NpcDeepLdIqLayout.take r i)=1 -> False.
Proof.
 intros B I X Y. pose proof (proj1 (taken r i ltac:(lia) I Y)) as A.
 pose proof (exclude l i ltac:(lia) I (proj2 (taken l i ltac:(lia) I X))) as F.
 destruct l as [|[|[|l]]];destruct r as [|[|[|[|r]]]];try lia;
 repeat (rewrite before in F by lia;cbn beta iota in F;apply orb_false_iff in F as [F ?]);congruence.
Qed.
End View.
End PipelineAgTake.
