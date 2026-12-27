From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.
Module PipelineFrontSeqCounter.
Definition rhs p n :=match row_at cells p n with Some (RV.Eqn _ _ _ _ e)=>e|_=>node 0 end.
Lemma drive d st k w p n e x: observed d st -> row_at cells p n=Some (RV.Eqn k w false None e) ->
 ev d st e=value w x -> rd d st k=value w x.
Proof.
 intros H T U. pose proof (proj1 (lookup _ _ H _ _ _ T)) as D.
 rewrite (read_eq _ _ k D). exact (NS.driver_value _ _ _ _ _ _ _ (Frame.drive _ _ H) T eq_refl D U).
Qed.
Definition a369 := Eval vm_compute in rhs 485 13.
Definition a370 := Eval vm_compute in rhs 485 16.
Definition a371 := Eval vm_compute in rhs 485 19.
Definition a372 := Eval vm_compute in rhs 485 22.
Definition a373 := Eval vm_compute in rhs 485 25.
Definition a374 := Eval vm_compute in rhs 485 28.
Definition a375 := Eval vm_compute in rhs 485 31.
Definition a376 := Eval vm_compute in rhs 485 34.
Definition a377 := Eval vm_compute in rhs 486 753.
Definition a378 := Eval vm_compute in rhs 492 243.
Definition a379 := Eval vm_compute in rhs 500 359.
Definition a380 := Eval vm_compute in rhs 486 754.
Definition a381 := Eval vm_compute in rhs 501 454.
Definition a382 := Eval vm_compute in rhs 502 128.
Definition a383 := Eval vm_compute in rhs 502 714.
Definition a385 := Eval vm_compute in rhs 503 618.
Definition a386 := Eval vm_compute in rhs 504 365.
Definition a387 := Eval vm_compute in rhs 504 749.
Definition a388 := Eval vm_compute in rhs 506 83.
Definition a390 := Eval vm_compute in rhs 508 714.
Section Count.
Variables d st:State.
Hypothesis H:observed d st.
Variable x:nat.
Hypothesis X:(x<8)%nat.
Hypothesis v0:rd d st 160133=value 1 (Z.b2z (Nat.leb 0 x)).
Hypothesis v1:rd d st 160144=value 1 (Z.b2z (Nat.leb 1 x)).
Hypothesis v2:rd d st 160154=value 1 (Z.b2z (Nat.leb 2 x)).
Hypothesis v3:rd d st 160165=value 1 (Z.b2z (Nat.leb 3 x)).
Hypothesis v4:rd d st 160178=value 1 (Z.b2z (Nat.leb 4 x)).
Hypothesis v5:rd d st 160188=value 1 (Z.b2z (Nat.leb 5 x)).
Hypothesis v6:rd d st 160199=value 1 (Z.b2z (Nat.leb 6 x)).
Hypothesis v7:rd d st 160210=value 1 (Z.b2z (Nat.leb 7 x)).
Lemma r369:rd d st 160369=value 1 (Z.b2z (Nat.ltb x 0)).
Proof.
 apply (drive d st _ _ 485 13 a369 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a369. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v0.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r370:rd d st 160370=value 1 (Z.b2z (Nat.ltb x 1)).
Proof.
 apply (drive d st _ _ 485 16 a370 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a370. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v1.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r371:rd d st 160371=value 1 (Z.b2z (Nat.ltb x 2)).
Proof.
 apply (drive d st _ _ 485 19 a371 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a371. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v2.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r372:rd d st 160372=value 1 (Z.b2z (Nat.ltb x 3)).
Proof.
 apply (drive d st _ _ 485 22 a372 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a372. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v3.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r373:rd d st 160373=value 1 (Z.b2z (Nat.ltb x 4)).
Proof.
 apply (drive d st _ _ 485 25 a373 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a373. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v4.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r374:rd d st 160374=value 1 (Z.b2z (Nat.ltb x 5)).
Proof.
 apply (drive d st _ _ 485 28 a374 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a374. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v5.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r375:rd d st 160375=value 1 (Z.b2z (Nat.ltb x 6)).
Proof.
 apply (drive d st _ _ 485 31 a375 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a375. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v6.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r376:rd d st 160376=value 1 (Z.b2z (Nat.ltb x 7)).
Proof.
 apply (drive d st _ _ 485 34 a376 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a376. cbn [evalExpr sfbits]. fold (rd d st). rewrite !v7.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r377:rd d st 160377=value 8 (nth x [1;3;7;15;31;63;127;255] 0).
Proof.
 apply (drive d st _ _ 486 753 a377 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a377. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r369,!r370,!r371,!r372,!r373,!r374,!r375,!r376.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r378:rd d st 160378=value 8 (nth x [2;4;8;16;32;64;128;0] 0).
Proof.
 apply (drive d st _ _ 492 243 a378 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a378. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r377.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r379:rd d st 160379=value 8 (nth x [2;4;8;16;32;64;128;0] 0).
Proof.
 apply (drive d st _ _ 500 359 a379 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a379. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r369,!r370,!r371,!r372,!r373,!r374,!r375,!r376,!r378.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r380:rd d st 160380=value 1 (Z.b2z (Nat.ltb x 7)).
Proof.
 apply (drive d st _ _ 486 754 a380 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a380. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r369,!r370,!r371,!r372,!r373,!r374,!r375,!r376.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r381:rd d st 160381=value 3 (nth x [1;2;0;0;0;0;0;0] 0).
Proof.
 apply (drive d st _ _ 501 454 a381 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a381. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r382:rd d st 160382=value 3 (nth x [1;2;3;0;0;0;0;0] 0).
Proof.
 apply (drive d st _ _ 502 128 a382 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a382. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379,!r381.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r383:rd d st 160383=value 3 (nth x [1;2;3;4;0;0;0;0] 0).
Proof.
 apply (drive d st _ _ 502 714 a383 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a383. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379,!r382.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r385:rd d st 160385=value 3 (nth x [1;2;3;4;5;0;0;0] 0).
Proof.
 apply (drive d st _ _ 503 618 a385 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a385. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379,!r383.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r386:rd d st 160386=value 3 (nth x [1;2;3;4;5;6;0;0] 0).
Proof.
 apply (drive d st _ _ 504 365 a386 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a386. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379,!r385.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r387:rd d st 160387=value 3 (nth x [1;2;3;4;5;6;7;0] 0).
Proof.
 apply (drive d st _ _ 504 749 a387 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a387. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r379,!r386.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r388:rd d st 160388=value 4 (Z.of_nat x+1).
Proof.
 apply (drive d st _ _ 506 83 a388 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a388. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r380,!r387.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
Lemma r390:rd d st 160390=value 7 (4*(Z.of_nat x+1)).
Proof.
 apply (drive d st _ _ 508 714 a390 _ H ltac:(vm_compute;reflexivity)).
 unfold ev,a390. cbn [evalExpr sfbits]. fold (rd d st). rewrite !r388.
 revert X. generalize x. intros z B. do 8 (destruct z;[reflexivity|]);lia.
Qed.
End Count.
End PipelineFrontSeqCounter.
