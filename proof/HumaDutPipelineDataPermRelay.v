From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
From Huma Require Import HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbPropagate HumaDutPipelineDataBit HumaDutPtwNextDSolve HumaDutNpcDeepStaTlbPath.
Module PipelineDataPermRelay.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn NpcDeepStaTlbSource.
Definition perm (i:Z):point:=(271555,i).
Definition targets x j:=[perm j;(stop_at x,j)]++(if prior x=?0 then [] else [(prior x,j+1)]).
Definition run f g x h:=let j:=Z.of_nat h in
 NpcDeepStaTlbPath.check (targets x j) f g (extended (merge x) (extra x) (pack0(body x))) []
  (Some(fst(dest(body x)),j+1)).
Definition verify f g x:=forallb (run f g x) (seq 0 8).
Lemma all:forallb (verify (cache cells pages) (cache inputs [2;3]%nat)) rows=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineDataPermRelay.
