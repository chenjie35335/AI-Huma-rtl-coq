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
Module CsrPathIqOperandRaw.
Import GprPositivePins GprPositiveBit GprPositiveOp.
Record bus:=Pins {mid:link;allow:link;forbid:link;system:link;imm:link}.
Definition pins i:=nth i [
 Pins (L 134801 506 148) (L 134797 407 11) (L 134793 403 425) (L 132832 394 16) (L 133112 400 63);
 Pins (L 137288 506 172) (L 137287 407 35) (L 137286 403 459) (L 135364 394 78) (L 135612 400 103);
 Pins (L 139808 506 196) (L 139800 407 59) (L 139790 403 493) (L 137906 394 140) (L 138094 401 33);
 Pins (L 142327 506 220) (L 142323 407 83) (L 142320 403 527) (L 140445 394 202) (L 140626 401 73);
 Pins (L 144880 506 244) (L 144879 407 107) (L 144877 403 561) (L 142942 394 264) (L 143146 401 113);
 Pins (L 147405 506 268) (L 147397 407 131) (L 147394 404 25) (L 145427 394 326) (L 145703 401 153);
 Pins (L 149901 507 20) (L 149898 407 155) (L 149897 404 59) (L 147958 394 388) (L 148203 401 193);
 Pins (L 152394 507 44) (L 152387 407 179) (L 152384 404 93) (L 150478 394 450) (L 150689 401 233)] (Pins (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Lemma circuit i:(i<8)%nat ->
 let p:=pins i in let x:=GprPermitPins.port i in
 drives (system p) 1 (test (queue x) 115) /\ atwidth (imm p) 1 /\
 drives (forbid p) 1 (band (op (system p)) (op (imm p))) /\
 drives (allow p) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (forbid p)))) /\
 drives (mid p) 1 (band (tap_expr 1 (t (root (bits x)) 22 14)) (op (allow p))) /\
 drives (CsrPathIqOperandFlow.pin i) 1 (band (op (mid p)) (op (valid x))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma raw d st i:observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in code st (queue x)=51 ->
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
 pose proof (GprPositiveBit.tap d st H _ _ 15 true (width _ _ Tree) ltac:(lia) ltac:(lia)
    (CsrPathIqOperandVec.request _ _ H _ 15 I ltac:(lia) K)) as HI.
 pose proof (GprPositiveBit.tap d st H _ _ 14 true (width _ _ Tree) ltac:(lia) ltac:(lia)
    (CsrPathIqOperandVec.request _ _ H _ 14 I ltac:(lia) K)) as LO.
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
End CsrPathIqOperandRaw.
