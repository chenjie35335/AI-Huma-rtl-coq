From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutBus.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus.
From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutGprPermitTree.

From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast.
From Huma Require Import HumaDutStqFastTypeQBDFloat HumaDutGprPositivePins HumaDutStqFastTypeQBDFlow HumaDutMatchDecodeBus.
Module StqFastTypeQBDFloatPins.

Import WbRobMask StqFastTypeQBDFloat GprPositivePins StqFastTypeQBDFlow.
Definition other_input i:=nth i [(ReadZero.L 133838 394 70);(ReadZero.L 136360 394 132);(ReadZero.L 138855 394 194);(ReadZero.L 141347 394 256);(ReadZero.L 143883 394 318);(ReadZero.L 146427 394 380);(ReadZero.L 148963 394 442);(ReadZero.L 151458 394 504)] (ReadZero.L 0 0 0).

Fixpoint seal i v:=match v with
 | Mask l c (Loose p) =>Mask l c (if c=?51 then Off p (other_input i) else Loose p)
 | Union l a b => Union l (seal i a) (seal i b)
 | _=>v
 end.
Definition tree i:=seal i (fp (GprPositivePins.port i)).
Definition operand q:=join 6 5 (RV.lit 1 0) (piece q 31 5).
Definition pins i:=
 let x:=GprPermitPins.port i in let q:=queue x in let a:=op (valid x) in
 id q=MatchDecodeBus.queue_key i /\
 drives (source_addr i) 6 (band (operand q) (mask6 a)) /\
 drives (source_fp i) 1 (band (tap_expr 1 (t (root (tree i)) 7 4)) a).
Lemma each i:(i<8)%nat -> pins i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma complete : let f:=cache ps in forallb (fun i=>certify f (tree i)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma certified i:(i<8)%nat -> certify (cache ps) (tree i)=true.
Proof.
 pose proof complete as X. cbv zeta in X.
 intro I. exact (proj1 (forallb_forall _ _) X i ltac:(apply in_seq;lia)).
Qed.
End StqFastTypeQBDFloatPins.
