From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
Module PipelineDataRelay.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn NpcDeepStaTlbSource NpcDeepStaTlbPath.
Definition matched i:=nth i [90524;91071;91616;92144;92686;93227;93953] 0.
Definition leaf i j fs p q:=
 let x:=port i in
 (samepoint p (id(terminal x),60) && samepoint q (id(terminal x),29+j) && known fs (matched i,0) true) ||
 (negb (id(prev x)=?0) && samepoint p (id(prev x),61) && samepoint q (id(prev x),30+j)) ||
 (samepoint p (90061,0) && samepoint q (236237,j)).
Definition run f g i h:=let j:=Z.of_nat h in let x:=relay_of(port i) in
 PipelineDataPath.check (leaf i j) f g (extended (merge x) (extra x) (pack0(body x))) []
  (Some(fst(dest(body x)),61)) (Some(fst(dest(body x)),30+j)).
Definition verify f g i:=forallb (run f g i) (seq 0 20).
Lemma all:forallb (verify (cache cells pages) (cache inputs [2;3]%nat)) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineDataRelay.
