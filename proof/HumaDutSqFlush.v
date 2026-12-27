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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
Module SqFlush.
Section Logic.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma miss_store k p n v :
  Npc.ty st 0 = 6 -> 0 <= v < 2^5 -> v <> 6 ->
  row_at cells p n = Some (assignment k 1 (Npc.eq_type 0 v)) ->
  B k false.
Proof.
  intros S V D A.
  pose proof (Npc.tests d st H 0 k p n v ltac:(vm_compute;repeat constructor;discriminate) V A) as T.
  rewrite S,(proj2 (Z.eqb_neq 6 v) ltac:(lia)) in T. exact T.
Qed.
Lemma ordinary :
  Npc.ty st 0 = 6 -> RobFlags.on st 0 5 = false ->
  B 89876 (flag st 89894).
Proof.
  intros S P.
  pose proof (miss_store 89882 218 292 7 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as U.
  pose proof (miss_store 89893 218 296 9 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as V.
  pose proof (miss_store 89880 218 290 14 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as W.
  pose proof (miss_store 89881 218 291 15 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as X.
  pose proof (miss_store 89883 218 293 12 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as Y.
  pose proof (miss_store 89884 218 294 13 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as Z.
  pose proof (miss_store 89877 218 289 10 S ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as T.
  pose proof (tap_bit _ _ H 89894 250 235 ltac:(vm_compute;auto)) as K.
  pose proof (gate_or _ _ H 89869 222 267 89882 89893 _ _ ltac:(vm_compute;reflexivity) U V) as A.
  pose proof (gate_or _ _ H 89870 247 157 89869 89880 _ _ ltac:(vm_compute;reflexivity) A W) as A1.
  pose proof (gate_or _ _ H 89871 250 236 89870 89881 _ _ ltac:(vm_compute;reflexivity) A1 X) as A2.
  pose proof (gate_or _ _ H 89872 251 84 89871 89883 _ _ ltac:(vm_compute;reflexivity) A2 Y) as A3.
  pose proof (gate_or _ _ H 89873 266 47 89872 89884 _ _ ltac:(vm_compute;reflexivity) A3 Z) as A4.
  pose proof (gate_or _ _ H 89874 267 630 89873 89877 _ _ ltac:(vm_compute;reflexivity) A4 T) as A5.
  pose proof (gate_or _ _ H 89875 268 60 89874 89894 _ _ ltac:(vm_compute;reflexivity) A5 K) as A6.
  pose proof (RobFlags.field_at d st H 0 5 ltac:(lia) ltac:(lia)) as J. rewrite P in J.
  pose proof (RobFlags.either d st H (HumaDutResult.Result.P 89876 268 463)
    (node 89875) (RobFlags.field 0 5) _ _ ltac:(vm_compute;reflexivity) A6 J) as A7.
  rewrite orb_false_r in A7. exact A7.
Qed.
Lemma no_flush i :
  (i<8)%nat -> EdgeRetire.rob_valid st i = 1 -> LdEnable.trap st = false ->
  Npc.ty st i = 6 -> (i = 0%nat -> RobFlags.on st i 5 = false) ->
  flush st = false.
Proof.
  intros N V T S P. destruct (flush st) eqn:F;[|reflexivity].
  assert (M : word st 58583 = 1).
  { apply (NpcRob.flush_mask d st H). unfold flush,flag in F. apply Z.eqb_eq in F. lia. }
  assert (I : i = 0%nat).
  { unfold EdgeRetire.rob_valid in V. rewrite M in V.
    do 8 (destruct i;[reflexivity || discriminate V|]). lia. }
  subst i. pose proof (ordinary S (P eq_refl)) as Y.
  pose proof (proj1 (CsrIrq.actual d st H)) as A.
  pose proof (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto)) as G.
  pose proof (CsrIrq.lor _ _ H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A G) as U.
  pose proof (CsrIrq.lor _ _ H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) Y A) as W.
  pose proof (CsrIrq.land _ _ H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) U W) as R.
  unfold flush in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
  unfold LdEnable.trap,CsrIrq.synchronous in T. rewrite (ReadRoute.bit_value _ _ _ _ Y) in T.
  destruct (CsrIrq.taken st),(flag st 58453),(flag st 89894);discriminate.
Qed.
End Logic.
End SqFlush.
