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
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5.

From Huma Require Import HumaDutStqFastTypeQBHeldLaunch.
From Huma Require Import HumaDutStqFastTypeQBHeldMaskGate HumaDutStqFastTypeQBWakePlans HumaDutPipelineCarryMask.
Module PipelineWakeAluPins.
Import StqFastTypeQBHeldMaskGate StqFastTypeQBWakePlans.
Lemma pins u:(u<6)%nat -> exists a f t x m b,wired u (port u) a f t x m b.
Proof.
 intro U. destruct (lt_dec u 4) as [I|I].
 { replace (port u) with (PipelineCarryMask.port u);[apply PipelineCarryMask.pins;exact I|].
   destruct u as [|[|[|[|u]]]];try reflexivity;lia. }
 assert (u=4%nat \/ u=5%nat) as [->| ->] by lia.
 - exists ExAluDispatch4.path,ExAluDispatch4.fresh,ExAluDispatch4.old,(L 236878 849 906),(L 52892 59 121),(L 52908 312 153).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch4.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch4.captured|]. split;[exact ExAluDispatch4.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch5.path,ExAluDispatch5.fresh,ExAluDispatch5.old,(L 236269 849 297),(L 52913 59 122),(L 52929 312 155).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch5.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch5.captured|]. split;[exact ExAluDispatch5.chosen|].
   vm_compute;repeat constructor;discriminate.
Qed.
End PipelineWakeAluPins.
