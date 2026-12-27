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
From Huma Require Import HumaDutCsrPathIqOperandVec HumaDutCsrPathIqOperandFlow HumaDutCsrPathIqEnBit HumaDutGprPositiveFields.
From Huma Require Import HumaDutCsrPathIqOperandRaw.
Module PipelineOperandBranchRaw.
Import GprPositivePins GprPositiveBit GprPositiveOp CsrPathIqOperandRaw.
Definition pin i:= nth i [(L 133205 394 50);(L 135738 394 112);(L 138258 394 174);(L 140818 394 236);(L 143316 394 298);(L 145802 394 360);(L 148323 394 422);(L 150841 394 484)] (L 0 0 0).
Lemma marked i:(i<8)%nat -> let x:=GprPermitPins.port i in
 drives (pin i) 1 (test (queue x) 99) /\
 CsrPathIqOperandVec.enabled 15 (bits x) (id (pin i))=true /\
 CsrPathIqOperandVec.enabled 14 (bits x) (id (pin i))=true.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma raw d st i:observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in code st (queue x)=99 ->
 GprPositiveFields.fault st (queue x)=0 ->
 word st (id (NpcDeepSrcFlow.pin i))=1 /\ word st (id (CsrPathIqOperandFlow.pin i))=1.
Proof.
 intros H I x K F.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_). fold x in Q,Tree.
 pose proof (proj2 (GprPositivePins.wires i I)) as R. unfold field in R. cbv zeta in R.
 rewrite !andb_true_iff in R. destruct R as [[[[[[[[[[[[V _] _] _] _] _] _] _] _] _] _] _] _].
 pose proof (proj2 (piece_value _ _ H _ Q 10 1 ltac:(lia) ltac:(lia) ltac:(lia))) as X.
 change (ev d st (piece (queue x) 10 1)=value 1 (GprPositiveFields.fault st (queue x))) in X. rewrite F in X.
 pose proof (inv _ _ H _ _ false V X) as OK.
 destruct (marked _ I) as (D0&G0&G1). fold x in D0,G0,G1.
 assert (C0:PhysicalGuard.read d st (id (pin i)) true).
 { destruct (good_tap d st H 7 (t (queue x) 43 11) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [_ A].
   fold (code st (queue x)) in A. rewrite K in A.
   apply (compute _ _ H _ _ _ _ _ _ D0). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev in A. rewrite A. reflexivity. }
 pose proof (GprPositiveBit.tap d st H _ _ 15 true (width _ _ Tree) ltac:(lia) ltac:(lia)
    (CsrPathIqOperandVec.set 15 ltac:(lia) d st H _ _ _ Tree G0 C0)) as HI.
 pose proof (GprPositiveBit.tap d st H _ _ 14 true (width _ _ Tree) ltac:(lia) ltac:(lia)
    (CsrPathIqOperandVec.set 14 ltac:(lia) d st H _ _ _ Tree G1 C0)) as LO.
 split.
 - pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true (CsrPathIqEnBit.circuit _ I) HI OK) as Y.
   unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Y)). reflexivity.
 - destruct (circuit _ I) as (S0&W&B&N&M&D).
   set (p:=pins i) in *. fold x in S0.
   assert (Z:PhysicalGuard.read d st (id (system p)) false).
   { destruct (good_tap d st H 7 (t (queue x) 43 11) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [_ A].
     fold (code st (queue x)) in A. rewrite K in A.
     apply (compute _ _ H _ _ _ _ _ _ S0). unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits].
     unfold ev in A. rewrite A. reflexivity. }
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ false _ B Z (tap_bit _ _ H _ _ _ W)) as Y.
   pose proof (TrapLogic.inv _ _ H _ _ _ _ false N Y) as P.
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true M LO P) as O.
   pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true D O OK) as E.
   unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ E)). reflexivity.
Qed.
End PipelineOperandBranchRaw.
