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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutMatchFtqLogic HumaDutMatchDiagTrace
  HumaDutPtwNextDirect.
Import ArbBus StqWrite.
From Huma Require Import HumaDutPtwNextRefill.
Import PtwRefill.
From Huma Require Import HumaDutPipelineVpnRefill HumaDutPipelineVpnResponse.
Module PipelineVpnSource.
Import PipelineVpnRefill.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Local Notation Field k i := (field_at st k i).
Hypothesis T0:word st 262132=word st 271567.
Variable i:Z.
Hypothesis I:29<=i<49.
Lemma response : PhysicalGuard.read d st 160023 false ->
  ev d st (tap_expr 1 pending)=value 1 1 ->
  Field 330059 (1+i)=result st i.
Proof.
  intros V X. destruct ports as (_ & A & B & _).
  pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as R.
  rewrite (through _ _ H 330059 196 44 (node 159374) fill apply_resp _ (1+i)
    ltac:(vm_compute;reflexivity) B A eq_refl ltac:(vm_compute;reflexivity) R).
  destruct (F 159374);[|exact (resp_bit _ _ I)].
  rewrite fill_bit by lia. exact (PipelineVpnResponse.packed_word _ _ H U T0 i V X R I).
Qed.
Lemma upper : PhysicalGuard.read d st 160023 false ->
  Field 329876 i=result st i.
Proof.
  intro V. destruct ports as (_ & _ & _ & T & G & _ & P).
  pose proof (RobFlags.bit_at _ _ H _ P) as A.
  rewrite (through _ _ H 329876 217 186 (tap_expr 1 pending) held first _ i
    ltac:(vm_compute;reflexivity) G T eq_refl ltac:(vm_compute;reflexivity) A).
  destruct (pick st 1 pending =? 1).
  - rewrite (PipelineVpnRefill.held_bit _ _ I),(PtwRefill.pass _ _ H U 330061 198 181 160023 381722 330060 122 1126 197 79 (1+i)
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
    destruct (PhysicalPc.get _ _ H 330059 122 196 44 ltac:(vm_compute;auto)) as [W X].
    pose proof (mux_value _ _ H 330060 122 197 79 (tap_expr 1 pending) 330059 381721 _
      ltac:(vm_compute;reflexivity) ltac:(lia) W A X
      (U 381721 8%nat 1125%nat ltac:(vm_compute;reflexivity))) as Y.
    rewrite (proj1 (typed _ _ H 197 79 330060 122 ltac:(vm_compute;auto))) in Y.
    unfold field_at,word at 1. rewrite Y. exact (response V A).
  - exact (first_bit _ _ I).
Qed.
Lemma last : Field 330096 (1+i)=result st i.
Proof.
  destruct ports as (A & _ & _ & _ & _ & T & _).
  pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as C.
  rewrite (through _ _ H 330096 246 138 (node 160023) latch final_bus _ (1+i)
    ltac:(vm_compute;reflexivity) A T eq_refl ltac:(vm_compute;reflexivity) C).
  destruct (F 160023);[exact (latch_bit _ _ I)|].
  rewrite (last_bit _ _ I),(PtwRefill.pass _ _ H U 329877 221 702 160023 381584 329876 119 988 217 186 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  exact (upper C).
Qed.
Lemma allow : field_at st 329872 (1+i)=result st i.
Proof.
  pose proof (tap_bit _ _ H 160081 360 596 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 160082 360 597 ltac:(vm_compute;auto)) as B.
  pose proof (tap_bit _ _ H 160083 360 598 ltac:(vm_compute;auto)) as C.
  rewrite (PtwRefill.guard _ _ H 329872 391 751 160081 360 596 latch 329864 389 155 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160081);[exact (latch_bit _ _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329864 389 155 160081 381581 329863 122 985 387 271 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.guard _ _ H 329863 387 271 160082 360 597 latch 329849 385 4 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160082);[exact (latch_bit _ _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329849 385 4 160081 381573 329848 122 977 383 842 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329848 383 842 160082 381572 329847 122 976 381 664 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.guard _ _ H 329847 381 664 160083 360 598 latch 329731 380 517 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160083);[exact (latch_bit _ _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329731 380 517 160081 381494 329730 122 898 378 367 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329730 378 367 160082 381493 329729 122 897 365 299 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.pass _ _ H U 329729 365 299 160083 381492 329728 122 896 361 3 (1+i)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  rewrite (through _ _ H 329728 361 3 (node 160114) (Wire 122 (Tap 330096 122 None 246 138)) latch _ (1+i)
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat split) (proj1 ports) eq_refl
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))).
  destruct (F 160114);[exact last|exact (latch_bit _ _ I)].
Qed.
End Logic.
End PipelineVpnSource.

