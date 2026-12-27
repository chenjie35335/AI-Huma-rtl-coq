From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2.
Import WalkPorts.
From Huma Require Import HumaDutCsrAlias HumaDutCsrPrecise HumaDutCsrExact HumaDutCsrEvent.
From Huma Require Import HumaDutWalkTrace HumaDutPipelineWalkReverse.
Module PipelineWalkContract.
Import PipelineWalkReverse.
Theorem reverse init env s k :
 DutTrace.legal init env s k ->
 let st:=fst(s k) in let i:=Slots.slot (env k) in
 PhysicalGuard.active st ->
 (forall n,(2<=n<=11)%nat -> PhysicalEvent.passes st n) ->
 WalkTrace.contract st i.
Proof.
 intros L st i A P.
 destruct (at_edge _ _ _ _ L) as [d H]. destruct (Slots.on_trace _ _ _ _ L) as [_ S0].
 split;[|split].
 - intro F. pose proof (enabled d st H A 829 877 334329 829 303 102891 828 894 206642 828 783 100163
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) F) as G.
   split.
   + exact (valid d st H 5 104223 105 99 362351 _ ltac:(vm_compute;auto)
       ltac:(vm_compute;reflexivity) (S0 _ p0v_checked)
       (report st 362350 362351 (P 2%nat ltac:(lia)) (port d st H 4 334329 362350 ltac:(vm_compute;reflexivity) G))).
   + exact (matched d st H 829 300 102910 7 362353 104252 100166 105 100 828 891 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       (S0 _ p0a_checked) (report st 362352 362353 (P 3%nat ltac:(lia))
        (port d st H 6 334329 362352 ltac:(vm_compute;reflexivity) G))).
 - intro F. pose proof (enabled d st H A 830 351 334328 829 876 102922 829 301 206649 828 892 100179
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;reflexivity) F) as G.
   split.
   + exact (valid d st H 9 104293 105 102 362355 _ ltac:(vm_compute;auto)
       ltac:(vm_compute;reflexivity) (S0 _ p1v_checked)
       (report st 362354 362355 (P 4%nat ltac:(lia)) (port d st H 8 334328 362354 ltac:(vm_compute;reflexivity) G))).
   + exact (matched d st H 829 302 102938 11 362357 104318 100188 105 103 828 893 32 _
       ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
       (S0 _ p1a_checked) (report st 362356 362357 (P 5%nat ltac:(lia))
        (port d st H 10 334328 362356 ltac:(vm_compute;reflexivity) G))).
 - exact (fetch init env s k L A (fun n B=>P n ltac:(lia))).
Qed.
Theorem iff_ports init env s k :
 DutTrace.legal init env s k ->
 let st:=fst(s k) in let i:=Slots.slot (env k) in
 PhysicalGuard.active st ->
 ((forall n,(2<=n<=11)%nat -> PhysicalEvent.passes st n) <-> WalkTrace.contract st i).
Proof.
 intros L st i A. split;[exact (reverse _ _ _ _ L A)|exact (WalkTrace.check _ _ _ _ L)].
Qed.
End PipelineWalkContract.
