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
Module PtwSource.
Lemma held_bit st : cut (val st held) 60 1 = field_at st 330061 61.
Proof.
  change (bitSlice (bitSlice (word st 330061) 1 120) 60 61=bitSlice (word st 330061) 61 62).
  apply Z.bits_inj'. intros i I.
  rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite <- !Z.shiftr_div_pow2 by lia.
  destruct (Z_lt_ge_dec i 1);[|now rewrite !Z.mod_pow2_bits_high by lia].
  rewrite !Z.mod_pow2_bits_low, !Z.shiftr_spec, Z.mod_pow2_bits_low,Z.shiftr_spec by lia.
  f_equal. lia.
Qed.
Lemma result_bit st : cut (val st final_bus) 61 1 = field_at st 329877 60.
Proof.
  cbn [val final_bus width]. rewrite !StqWrite.cut_split by lia. reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Local Notation Field k i := (field_at st k i).
Lemma alternate : F 159372=true -> F 271565=true.
Proof.
  intro A1.
  destruct (PtwDirect.hit _ _ H 159372 133 604 159368 158743 131 191 14 108 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A1) as [A2 _].
  destruct (PtwDirect.hit _ _ H 159368 131 191 159367 159365 105 670 129 887 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A2) as [A3 _].
  destruct (PtwDirect.hit _ _ H 159367 105 670 159339 159366 96 185 14 327 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A3) as [A4 _].
  destruct (PtwDirect.hit _ _ H 159339 96 185 159337 159338 58 127 14 313 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A4) as [A5 _].
  destruct (PtwDirect.hit _ _ H 159337 58 127 159336 271565 14 312 874 313 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A5) as [_ V]. exact V.
Qed.
Lemma word_ready : word st 159372=1 -> F 271565=true.
Proof. intro E. apply alternate. unfold flag. rewrite E. reflexivity. Qed.
Lemma from_client : cut (val st latch) 61 1=1 -> F 271565=true.
Proof.
  intro K. apply word_ready. rewrite <- K. symmetry.
  exact (ArbBus.slice _ _ _ 61 1 (Some (Tap 159372 1 None 133 604))
    H (proj1 ports) ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl).
Qed.
Lemma response : Field 330059 61=1 -> F 271565=true.
Proof.
  destruct ports as (_ & A & B & _).
  rewrite (through _ _ H 330059 196 44 (node 159374) fill apply_resp _ 61
    ltac:(vm_compute;reflexivity) B A eq_refl ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))).
  destruct (F 159374) eqn:T.
  - intro. exact (proj1 (PtwDirect.hit _ _ H 159374 119 291 271565 159373 874 313 115 266
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) T)).
  - rewrite (ArbBus.slice _ _ _ 61 1 (Some (Tap 159372 1 None 133 604)) H A
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). exact word_ready.
Qed.
Lemma upper : PhysicalGuard.read d st 160023 false ->
  Field 329876 60=1 -> F 271565=true.
Proof.
  intro V. destruct ports as (_ & _ & _ & T & G & _ & P).
  pose proof (RobFlags.bit_at _ _ H _ P) as A.
  rewrite (through _ _ H 329876 217 186 (tap_expr 1 pending) held first _ 60
    ltac:(vm_compute;reflexivity) G T eq_refl ltac:(vm_compute;reflexivity) A).
  destruct (pick st 1 pending =? 1).
  - rewrite held_bit,(PtwRefill.pass _ _ H U 330061 198 181 160023 381722 330060 122 1126 197 79 61
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
    destruct (PhysicalPc.get _ _ H 330059 122 196 44 ltac:(vm_compute;auto)) as [W X].
    pose proof (mux_value _ _ H 330060 122 197 79 (tap_expr 1 pending) 330059 381721 _
      ltac:(vm_compute;reflexivity) ltac:(lia) W A X
      (U 381721 8%nat 1125%nat ltac:(vm_compute;reflexivity))) as Y.
    rewrite (proj1 (typed _ _ H 197 79 330060 122 ltac:(vm_compute;auto))) in Y.
    unfold field_at,word at 1. rewrite Y. exact response.
  - rewrite (ArbBus.slice _ _ _ 60 1 (Some (Tap 159372 1 None 133 604)) H T
      ltac:(lia) ltac:(lia) ltac:(vm_compute;discriminate) eq_refl). exact word_ready.
Qed.
Lemma last : Field 330096 61=1 -> F 271565=true.
Proof.
  destruct ports as (A & _ & _ & _ & _ & T & _).
  pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as C.
  rewrite (through _ _ H 330096 246 138 (node 160023) latch final_bus _ 61
    ltac:(vm_compute;reflexivity) A T eq_refl ltac:(vm_compute;reflexivity) C).
  destruct (F 160023);[exact from_client|].
  rewrite result_bit,(PtwRefill.pass _ _ H U 329877 221 702 160023 381584 329876 119 988 217 186 60
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  exact (upper C).
Qed.
End Logic.
End PtwSource.
