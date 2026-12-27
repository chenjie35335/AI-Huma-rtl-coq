From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdWrite.
Module StqFastTypeQBDSelect.
Import StqFastTypeQBStdTree.
Fixpoint masks (f:nat -> Z*Z) v :=
 match v with
 | Mask _ i t => (key t=?fst (f i)) && match offset t with Some o=>o=?snd (f i)|None=>false end
 | Merge _ l r=>masks f l && masks f r
 end.
Lemma selected st f v i : 0<=snd (f i) -> masks f v=true -> route st v i ->
 Z.testbit (word st (fst (f i))) (snd (f i))=true.
Proof.
 intro J. induction v as [l k t|l a A b B];cbn [masks route];rewrite andb_true_iff.
 - intros [K O] [<- P]. apply Z.eqb_eq in K.
   destruct (offset t) as [o|] eqn:E;try discriminate. apply Z.eqb_eq in O.
   unfold pick in P. rewrite E,K,O in P. apply Z.eqb_eq in P.

   rewrite Reclaim.extract in P by lia. exact P.
 - intros [X Y] [M|M];[apply A|apply B];assumption.
Qed.
Definition issue l:=nth l [(ReadZero.L 31264 133 40);(ReadZero.L 31273 163 208);(ReadZero.L 31283 197 295)] (L 0 0 0).
Definition write l:=nth l [(ReadZero.L 31513 524 529);(ReadZero.L 31519 539 852);(ReadZero.L 31526 573 409);(ReadZero.L 31532 619 335)] (L 0 0 0).

Definition sel l i := (id (issue l), Z.of_nat i).
Definition put i j := (id (write j), Z.of_nat i).
Lemma read_masks l : (l<3)%nat -> masks (sel l) (StqFastTypeQBStdIssue.ports l)=true.
Proof. do 3 (destruct l;[reflexivity|]);lia. Qed.
Lemma write_masks i : (i<16)%nat -> masks (put i) (StqFastTypeQBStdWrite.ports i)=true.
Proof. do 16 (destruct i;[reflexivity|]);lia. Qed.
End StqFastTypeQBDSelect.
