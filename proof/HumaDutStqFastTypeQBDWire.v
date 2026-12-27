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

Import Bus.

From Huma Require Import HumaDutStqFastTypeQBStdBus.

Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutStqFastTypeQBStdIssue.
Module StqFastTypeQBDWire.
Import StqFastTypeQBStdSlots.
Lemma whole i : (i<4)%nat -> exists t,B165.field (fresh i) 0 123=Some (Some t) /\ offset t=Some 0 /\ key t=source i.
Proof. do 4 (destruct i;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.

Lemma upper i : (i<4)%nat -> exists t,B165.field (fresh i) 123 42=Some (Some t) /\ offset t=Some 126 /\ key t=source i.
Proof. do 4 (destruct i;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.
End StqFastTypeQBDWire.
