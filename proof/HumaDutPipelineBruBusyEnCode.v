From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutGprPermitEval.
From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast GprPermitEval.

From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutCsrPathIqOperandVec HumaDutCsrPathIqEnBit HumaDutGprPositiveFields.
Module PipelineBruBusyEnCode.
Import GprPositivePins GprPositiveBit GprPositiveOp.
Definition pin i:=nth i [L 133196 394 49;L 135728 394 111;L 138245 394 173;L 140800 394 235;L 143309 394 297;L 145801 394 359;L 148305 394 421;L 150835 394 483] (L 0 0 0).
Lemma marked i : (i<8)%nat -> let x:=GprPermitPins.port i in
 drives_b (HumaDutWbRobMask.WbRobMask.cache GprPositivePins.ps) (pin i) 1 (test (queue x) 103)=true /\ CsrPathIqOperandVec.enabled 15 (bits x) (id (pin i))=true.
Proof. intros I. cbv zeta. unfold drives_b. rewrite HumaDutWbRobMask.WbRobMask.cache_ok. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma raw d st i:observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in code st (queue x)=103 ->
 GprPositiveFields.fault st (queue x)=0 ->
 word st (id (NpcDeepSrcFlow.pin i))=1.
Proof.
 intros H I x K F.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_). fold x in Q,Tree.
 pose proof (proj2 (GprPositivePins.wires i I)) as R. unfold field in R. cbv zeta in R.
 rewrite !andb_true_iff in R. destruct R as [[[[[[[[[[[[V _] _] _] _] _] _] _] _] _] _] _] _].
 pose proof (proj2 (piece_value _ _ H _ Q 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X.
 change (ev d st (piece (queue x) 10 1)=value 1 (GprPositiveFields.fault st (queue x))) in X. rewrite F in X.
 pose proof (inv _ _ H _ _ false V X) as OK.
 destruct (marked i I) as [D T].
 pose proof (opcode _ _ H _ Q _ _ D ltac:(lia)) as X0. rewrite K in X0.
 pose proof (CsrPathIqOperandVec.set 15 ltac:(lia) d st H _ _ _ Tree T X0) as Y0.
 pose proof (GprPositiveBit.tap d st H _ _ 15 true (width _ _ Tree) ltac:(lia) ltac:(lia) Y0) as HI.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true (CsrPathIqEnBit.circuit _ I) HI OK) as Y.
 unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Y)). reflexivity.
Qed.
End PipelineBruBusyEnCode.
