From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowRead.
From Huma Require Import HumaDutMatchFtqEdge HumaDutGprIqOneHot HumaDutMatchFtqLogic.

Module StqFastTypeQBHeldPick.
Import ReadZero MatchFtqBus GprIqLayout GprIqOneHot.
Definition taken l:=nth l [L 15898 134 248; L 15914 168 220; L 15993 198 357; L 16072 254 110; L 16086 271 90] (L 0 0 0).
Definition prev l:=match l with O=>RV.lit 64 0 | S p=>op (taken p) end.
Definition pin p:=CsrPathRowRead.mask p.
Lemma cert l : (l<5)%nat ->
 atwidth (out l) 64 /\ atwidth (taken l) 64 /\ atwidth (CsrPathRowRead.ingress (S l)) 64 /\
 drives (taken l) 64 (VExprBinOp VBinBOr (prev l) (op (out l))) /\
 drives (pin (S l)) 64 (VExprUniOp VUniNeg (RV.resize 64 (op (taken l)))).
Proof. intro J. do 5 (destruct l;[vm_compute; repeat split|]);lia. Qed.
Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Definition prior l:=match l with O=>0 | S p=>val (taken p) end.
Lemma update l : (l<5)%nat -> val (taken l)=Z.lor (prior l) (val (out l)).
Proof.
 intro J. destruct (cert _ J) as (A&_&_&C&_).
 assert (X:good d st 64 (prev l) (prior l)).
 { destruct l;[cbn [prior];split;[lia|reflexivity]|exact (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (cert l ltac:(lia)))) )]. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
   (set_bits _ _ 64 ltac:(lia) _ (op (out l)) _ _ X (PhysicalPc.get _ _ H _ _ _ _ A)))).
Qed.
Lemma blocked l : (l<5)%nat -> val (source (S l))=
 Z.land (val (CsrPathRowRead.ingress (S l))) (2^64-1-val (taken l)).
Proof.
 intro J. destruct (cert _ J) as (_&A&B&_&C).
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [W V].
 pose proof (proj1 (proj2 (CsrPathRowRead.row_mask (S l) ltac:(lia)))) as E.
 assert (T:good d st 64 (RV.resize 64 (op (taken l))) (val (taken l))).
 { split;[exact W|]. exact (Pack.resize_same d st 64 (op (taken l)) _ ltac:(lia) W V). }
 pose proof (wiring _ _ H _ _ _ _ _ _ C ltac:(lia) (invert d st 64 _ _ T)) as R.
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ E ltac:(lia)
   (clear_bits _ _ 64 ltac:(lia) (op (CsrPathRowRead.ingress (S l))) _ _ _ (PhysicalPc.get _ _ H _ _ _ _ B) R))).
Qed.
Lemma added l p i : (l<=p<5)%nat -> Z.testbit (val (out l)) i=true ->
 Z.testbit (val (taken p)) i=true.
Proof.
 intros J A. induction p as [|p IH];rewrite update,Z.lor_spec by lia;apply orb_true_iff.
 - replace l with 0%nat in A by lia;auto.
 - destruct (Nat.eq_dec l (S p)) as [->|N];[auto|left;apply IH;lia].
Qed.
Lemma conflict l p i : (l<p<6)%nat -> (i<64)%nat ->
 pick st 1 (take l i)=1 -> pick st 1 (take p i)=1 -> False.
Proof.
 intros J I A B. destruct p as [|p];[lia|].
 apply Z.eqb_eq in A,B.
 change ((bitSlice (val (out l)) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in A.
 change ((bitSlice (val (out (S p))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in B.
 rewrite Reclaim.extract in A,B by lia.
 pose proof (GprIqOneHot.data d st (S p) H ltac:(lia)) as X. unfold val in B. rewrite X,Z.land_spec in B.
 apply andb_true_iff in B as [B _]. change (Z.testbit (val (source (S p))) (Z.of_nat i)=true) in B.
 rewrite blocked,Z.land_spec,MatchFtqEdge.invert_bit,(added l p _ ltac:(lia) A),andb_false_r in B by lia. discriminate.
Qed.
Theorem unique l p i : (l<6)%nat -> (p<6)%nat -> (i<64)%nat ->
 pick st 1 (take l i)=1 -> pick st 1 (take p i)=1 -> l=p.
Proof.
 intros L P I A B. destruct (Nat.lt_trichotomy l p) as [J|[E|J]].
 - contradiction (conflict l p i ltac:(lia) I A B).
 - exact E.
 - contradiction (conflict p l i ltac:(lia) I B A).
Qed.
End Step.
End StqFastTypeQBHeldPick.
