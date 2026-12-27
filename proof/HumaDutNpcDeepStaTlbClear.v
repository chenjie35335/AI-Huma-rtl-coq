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

From Huma Require Import HumaDutPtwNextDrobCheck.

From Huma Require Import HumaDutPtwNextDSolve.
From Huma Require Import HumaDutNpcDeepStaTlbPath.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn.

Module NpcDeepStaTlbClear.
Import PtwDrobCheck PtwDSolve NpcDeepStaTlbChainPpn.

Definition choices x:=[(stop_at x,60)]++(if prior x=?0 then [(90061,0)] else [(prior x,61)]).
Definition test f g x:=NpcDeepStaTlbPath.check (choices x) f g (extended (merge x) (extra x) (pack0(body x))) []
  (Some(fst(dest(body x)),61)).
Lemma correct:forallb (test (cache cells pages) (cache inputs [2;3]%nat)) rows=true.
Proof. vm_compute;reflexivity. Qed.
End NpcDeepStaTlbClear.
