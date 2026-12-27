From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqFastTypeQBHeldSlow HumaDutExDiv HumaDutExDivBus HumaDutExDivTag
 HumaDutExDivWin.
From Huma Require Import HumaDutNpcDeepLdIqDivide.
From Huma Require Import HumaDutNpcDeepLdIqLong.
Module NpcDeepLdIqBusy.
Import StqFastTypeQBHeldSlow NpcDeepLdIqLong.
Lemma div0 init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) 1 -> picked s j 1.
Proof.
 intros L J S.
 destruct (NpcDeepLdIqDivide.result _ _ _ _ _ _ _ _ _ L J ExDiv.checked0 ExDivTag.checked0
   ExDivBus.checked0 ExDivWin.checked0 S) as (q&Q&E&A&B&Ac&Keep&W&R).
 destruct (launch1 _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))
   (proj1 Q) E) as (k&K&F&C&D&P&G&Z).
 refine (NpcDeepLdIqLong.link s j 1%nat k q ltac:(lia) F (eq_trans A C) (eq_trans B D) P R _).
 split;[exact G|]. split;[exists q;split;[lia|exact (conj Z (conj Ac Keep))]|]. intros p T. destruct (Nat.lt_ge_cases p q) as [M|M];[|exact (W (Datatypes.S p) ltac:(lia))].
 exact (NpcDeepLdIqDivide.continued _ _ _ p ExDiv.lane0 (ReadZero.L 52789 296 95) (ReadZero.L 52793 352 187) (ReadZero.L 52794 355 266) (ReadZero.L 56826 348 233)
   (WbRobRetained.prefix _ _ _ _ (Datatypes.S p) L ltac:(lia)) ExDiv.checked0 (P p ltac:(lia)) ltac:(vm_compute;auto)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (proj2 (proj1 (proj2 Z) p ltac:(lia)))).
Qed.
Lemma div1 init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 slow (fst(s j)) 3 -> picked s j 3.
Proof.
 intros L J S.
 destruct (NpcDeepLdIqDivide.result _ _ _ _ _ _ _ _ _ L J ExDiv.checked1 ExDivTag.checked1
   ExDivBus.checked1 ExDivWin.checked1 S) as (q&Q&E&A&B&Ac&Keep&W&R).
 destruct (launch3 _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L ltac:(lia))
   (proj1 Q) E) as (k&K&F&C&D&P&G&Z).
 refine (NpcDeepLdIqLong.link s j 3%nat k q ltac:(lia) F (eq_trans A C) (eq_trans B D) P R _).
 split;[exact G|]. split;[exists q;split;[lia|exact (conj Z (conj Ac Keep))]|]. intros p T. destruct (Nat.lt_ge_cases p q) as [M|M];[|exact (W (Datatypes.S p) ltac:(lia))].
 exact (NpcDeepLdIqDivide.continued _ _ _ p ExDiv.lane1 (ReadZero.L 52861 296 99) (ReadZero.L 52865 352 189) (ReadZero.L 52866 355 268) (ReadZero.L 56906 348 236)
   (WbRobRetained.prefix _ _ _ _ (Datatypes.S p) L ltac:(lia)) ExDiv.checked1 (P p ltac:(lia)) ltac:(vm_compute;auto)
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (proj2 (proj1 (proj2 Z) p ltac:(lia)))).
Qed.
End NpcDeepLdIqBusy.
