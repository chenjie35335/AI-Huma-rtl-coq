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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
Module NpcDeepLdPickRequest.
Import NpcDeepLdPickMask NpcDeepLdPickPrefix NpcDeepLdCuts ReadZero.
Definition accept i := nth i [(L 95465 162 363);(L 95466 197 57);(L 95467 267 698);(L 95468 288 233)] (L 0 0 0).
Definition space i := nth i [(L 95432 161 434);(L 95440 196 18);(L 95447 247 353);(L 95454 268 513)] (L 0 0 0).
Definition anybit j := t (pre j) 64 63.
Definition freebit j := t (space j) 4 3.
Lemma signals j : (j<4)%nat ->
 proper 1 (anybit j) /\ proper 1 (freebit j) /\ atwidth (encoder j) 6 /\
 drives (accept j) 1 (la (tap_expr 1 (anybit j)) (tap_expr 1 (freebit j))).
Proof. intro J. do 4 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma passes q:0<=q<64 -> Z.testbit (word st 94451) q=false -> forall j,(j<4)%nat ->
 Z.testbit (request st j) q=false.
Proof.
 intros Q X j J.
 assert (U:atwidth (L 94451 108 234) 64) by (vm_compute;auto).
 pose proof (mask d st H q Q (L 95198 160 240) (op (L 94451 108 234)) (L 95197 157 130)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)
    (left d st H _ (L 94451 108 234) (conj U X))) as Y.
 pose proof (mask d st H q Q (L 95276 217 52) (op (L 95198 160 240)) (L 95275 198 20)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (left d st H _ _ Y)) as Z0.
 pose proof (mask d st H q Q (L 95354 269 621) (op (L 95276 217 52)) (L 95353 268 498)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (left d st H _ _ Z0)) as T.
 destruct j as [|[|[|[|j]]]];[exact X|exact (proj2 Y)|exact (proj2 Z0)|exact (proj2 T)|lia].
Qed.
Theorem valid j: (j<4)%nat -> flag st (id (accept j))=true ->
 NpcDeepLdAg.sent st (word st (id (encoder j)))=true.
Proof.
 intros J V. destruct (signals _ J) as (A&B&_&D).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D
   (RobFlags.bit_at _ _ H _ A) (RobFlags.bit_at _ _ H _ B))), andb_true_iff in V.
 destruct V as [X _].
 change ((bitSlice (word st (id (pre j))) 63 (63+1)=?1)=true) in X.
 rewrite Reclaim.extract in X by lia.
 destruct (scheduled _ _ H _ J X) as [Q T].
 destruct (NpcDeepLdAg.sent _ _) eqn:S;[reflexivity|].
 pose proof (proj2 (NpcDeepLdEligible.idle d st _ H Q S)) as F.
 rewrite (passes _ Q F _ J) in T. discriminate.
Qed.
End Circuit.
End NpcDeepLdPickRequest.
