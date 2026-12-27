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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutGprPermitEval.
From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast GprPermitEval.

From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutCsrPathIqOperandFlow HumaDutCsrPathIqEnBit HumaDutGprPositiveFields.
From Huma Require Import HumaDutCsrPathIqOperandRaw HumaDutCsrPathIqOperandImmOp.
Module CsrPathIqOperandImmRaw.
Import GprPositivePins GprPositiveBit GprPositiveOp CsrPathIqOperandRaw CsrPathIqOperandImmOp.
Lemma raw d st i:observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in supported (code st (queue x)) ->
 GprPositiveFields.fault st (queue x)=0 ->
 word st (id (NpcDeepSrcFlow.pin i))=Z.b2z (live (code st (queue x))) /\ word st (id (CsrPathIqOperandFlow.pin i))=0.
Proof.
 intros H I x K F.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_). fold x in Q,Tree.
 pose proof (proj2 (GprPositivePins.wires i I)) as R. unfold field in R. cbv zeta in R.
 rewrite !andb_true_iff in R. destruct R as [[[[[[[[[[[[V _] _] _] _] _] _] _] _] _] _] _] _].
 pose proof (proj2 (piece_value _ _ H _ Q 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X.
 change (ev d st (piece (queue x) 10 1)=value 1 (GprPositiveFields.fault st (queue x))) in X. rewrite F in X.
 pose proof (inv _ _ H _ _ false V X) as OK.
 destruct (request _ _ _ H I K) as [A B0]. fold x in A,B0.
 pose proof (GprPositiveBit.tap d st H _ _ 15 _ (width _ _ Tree) ltac:(lia) ltac:(lia) A) as HI.
 pose proof (GprPositiveBit.tap d st H _ _ 14 _ (width _ _ Tree) ltac:(lia) ltac:(lia) B0) as LO.
 split.
 - pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ true (CsrPathIqEnBit.circuit _ I) HI OK) as Y.
   unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Y)),Bool.andb_true_r. reflexivity.
 - destruct (circuit _ I) as (S0&W&B&N&M&D).
   set (p:=pins i) in *. fold x in S0.
   pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ N)) as P.
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ false _ M LO P) as O.
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ false true D O OK) as E.
   unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ E)). reflexivity.
Qed.
End CsrPathIqOperandImmRaw.
