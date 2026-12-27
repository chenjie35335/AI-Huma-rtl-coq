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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore HumaDutCsrIrq
 HumaDutReadRoute HumaDutRetire HumaDutEdge HumaDutEdgeRetire HumaDutPriority
 HumaDutIrqWindow HumaDutRobDoneBase HumaDutRobDoneGrant HumaDutRobDoneOccupancy.
Local Open Scope Z_scope.
Module ResetEmpty.
Import Bus Frame NativeStore LoadLogic.
Lemma empty d st : observed d st -> Done.count st=0 ->
 word st 58583=0 /\ flag st 89879=false.
Proof.
 intros H E.
 assert (N:flag st 58457=false).
 { destruct (flag st 58457) eqn:B;[|reflexivity].
   pose proof (proj2 (RobGrant.window d st H B)). lia. }
 pose proof (IrqWindow.blocked d st H N) as Z. split;[exact Z|].
 rewrite (RobGrant.single_mask d st H) in Z.
 pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity)
    (proj1 (CsrIrq.actual d st H)) (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto))) as S.
 pose proof (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity)
    S (tap_bit _ _ H 89878 269 585 ltac:(vm_compute;auto))) as F.
 rewrite (ReadRoute.bit_value _ _ _ _ F).
 destruct (CsrIrq.taken st || flag st 58453);[discriminate|reflexivity].
Qed.
End ResetEmpty.
