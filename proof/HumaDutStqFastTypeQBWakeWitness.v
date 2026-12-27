From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqDataForward.

From Huma Require Import HumaDutStqDataMerge HumaDutStqFastGate.
Module StqFastTypeQBWakeWitness.
Definition hit_port st a := exists i,(16<=i<27)%nat /\ StqDataMerge.hit st a (StqFastGate.feed i)=true.
Lemma fast st a : hit_port st a -> StqDataForward.fast st a=true.
Proof.
 intros (i&B&H). apply existsb_exists. exists (StqFastGate.feed i).
 split;[apply nth_In;change (i<27)%nat;lia|exact H].
Qed.
End StqFastTypeQBWakeWitness.
