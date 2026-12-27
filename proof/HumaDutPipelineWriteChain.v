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

From Huma Require Import HumaDutPipelineWriteHandoff.
Import PipelineWriteHandoff.
From Huma Require Import HumaDutPipelineWriteSpell.
Import PipelineWriteSpell.
Module PipelineWriteChain.
Definition continuous (s:nat->IFF) q k j:=forall t,(k<=t<j)%nat -> exists i,(14<=i<18)%nat /\ kept (fst(s t)) i q.
Lemma segment env s i q k j:(14<=i<18)%nat -> blocked env s i q k j -> continuous s q k j.
Proof. intros I (_&_&_&T) t U. exists i. exact (conj I (proj1 (T _ U))). Qed.
Lemma joined s q k p j: continuous s q k p -> continuous s q p j -> continuous s q k j.
Proof.
 intros A B t T. destruct (Nat.lt_ge_cases t p) as [R|R];[apply A;lia|apply B;lia].
Qed.
End PipelineWriteChain.
