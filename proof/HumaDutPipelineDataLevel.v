From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutNpcDeepStaTlbPath HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn.
From Huma Require Import HumaDutNpcDeepStaTlbSource.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutNpcDeepStaTlbPath HumaDutMatchDiagTrace HumaDutStqWrite HumaDutLoadCore.
Module PipelineDataLevel.
Import PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn NpcDeepStaTlbSource LoadLogic.
Definition test f g x:=NpcDeepStaTlbPath.check ([(271553,0);(stop_at x,49)]++(if prior x=?0 then [] else [(prior x,50)])) f g (extended (merge x) (extra x) (pack0(body x))) []
  (Some(fst(dest(body x)),50)).
Lemma all:forallb (test (cache cells pages) (cache inputs [2;3]%nat)) rows=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineDataLevel.
