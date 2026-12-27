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

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoWrite.
Module StqFastTypeQBWidthSelect.
Import StqFastTypeAmoTree.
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
Definition issue l:=nth l [(ReadZero.L 26933 133 38);(ReadZero.L 26950 163 205);(ReadZero.L 26968 197 291)] (ReadZero.L 0 0 0).
Definition write l:=nth l [(ReadZero.L 27506 524 528);(ReadZero.L 27513 539 851);(ReadZero.L 27519 573 408);(ReadZero.L 27526 619 334)] (ReadZero.L 0 0 0).

Definition sel l i := (id (issue l), Z.of_nat i).
Definition put i j := (id (write j), Z.of_nat i).
Lemma read_masks l : (l<3)%nat -> masks (sel l) (StqFastTypeAmoIssue.ports l)=true.
Proof. do 3 (destruct l;[reflexivity|]);lia. Qed.
Lemma write_masks i : (i<64)%nat -> masks (put i) (StqFastTypeAmoWrite.ports i)=true.
Proof. do 64 (destruct i;[reflexivity|]);lia. Qed.
End StqFastTypeQBWidthSelect.
