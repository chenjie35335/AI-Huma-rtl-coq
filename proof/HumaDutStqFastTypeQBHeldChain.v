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

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutStqFastTypeQBHeldOneIssue HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldDest.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan.

Module StqFastTypeQBHeldChain.
Import StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldLong StqFastTypeQBHeldSpan.
Definition path:=(nat->IFF)->nat->nat->nat->nat->Prop.
Definition earlier (circuit:path) (s:nat->IFF) j :=
 forall p n u,(0<p<j)%nat -> (n<128)%nat -> (u<6)%nat ->
 WbRob.enabled (fst(s p)) (win u)=true -> WbRob.rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 exists k,circuit s p n u k /\ emission s p n k u.
Definition origin (circuit:path) (s:nat->IFF) j n u :=
 exists k,circuit s j n u k /\ start s j n u k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag (fst(s j)) (win u) /\ singular s j n u k.
End StqFastTypeQBHeldChain.
