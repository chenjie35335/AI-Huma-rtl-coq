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
From Huma Require Import HumaDutWalkNextBarePhase HumaDutPipelineFetchInitial HumaDutPipelineFetchConsume HumaDutPipelineFetchInvariant HumaDutPipelineFetchVpnEdge HumaDutPtwNextPpn.
Module PipelineFetchBus.
Import PipelineVpnRefill.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Local Notation Field k i := (field_at st k i).

Hypothesis V:PhysicalGuard.read d st 160023 false.
Hypothesis T:(pick st 1 pending=?1)=true.
Hypothesis R:F 159374=false.
Lemma stored i:100<=i<122 -> Field 330061 i=Field 330097 (i-62).
Proof.
 intro I. destruct ports as (_ & A & B & _ & _ & _ & P).
 pose proof (RobFlags.bit_at _ _ H _ P) as X. rewrite T in X.
 rewrite (PtwRefill.pass _ _ H U 330061 198 181 160023 381722 330060 122 1126 197 79 i
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
 destruct (PhysicalPc.get _ _ H 330059 122 196 44 ltac:(vm_compute;auto)) as [W Y].
 pose proof (mux_value _ _ H 330060 122 197 79 (tap_expr 1 pending) 330059 381721 _
      ltac:(vm_compute;reflexivity) ltac:(lia) W X Y
      (U 381721 8%nat 1125%nat ltac:(vm_compute;reflexivity))) as Z0.
 rewrite (proj1 (typed _ _ H 197 79 330060 122 ltac:(vm_compute;auto))) in Z0.
 assert (Q:Field 330060 i=Field 330059 i) by (unfold field_at,word at 1;rewrite Z0;reflexivity).
 rewrite Q,(through _ _ H 330059 196 44 (node 159374) fill apply_resp _ i
    ltac:(vm_compute;reflexivity) B A eq_refl ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))),R.
 change (cut (parts (parts (word st 330097) (val st early) 60 1) (val st client) 61 61) i 1=Field 330097 (i-62)).
 split_bits. replace (i-61-1) with (i-62) by lia. reflexivity.
Qed.
Lemma middle i:100<=i<120 -> Field 329877 (i-1)=Field 330097 (i-62).
Proof.
 intro I. destruct ports as (_ & _ & _ & A & G & _ & P).
 pose proof (RobFlags.bit_at _ _ H _ P) as X.
 rewrite (PtwRefill.pass _ _ H U 329877 221 702 160023 381584 329876 119 988 217 186 (i-1)
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
 rewrite (through _ _ H 329876 217 186 (tap_expr 1 pending) held first _ (i-1)
    ltac:(vm_compute;reflexivity) G A eq_refl ltac:(vm_compute;reflexivity) X),T.
 change (cut (cut (word st 330061) 1 119) (i-1) 1=Field 330097 (i-62)).
 rewrite WalkPhase.nested by lia. replace (1+(i-1)) with i by lia. exact (stored i ltac:(lia)).
Qed.
Lemma top121:Field 329874 0=Field 330097 (121-62).
Proof.
 pose proof (RobFlags.bit_at _ _ H _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ports))))))) as X.
 rewrite (PtwRefill.pass _ _ H U 329874 221 701 160023 381583 329873 1 987 217 185 0
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
 rewrite (through _ _ H 329873 217 185 (tap_expr 1 pending) (Wire 1 (Tap 330061 122 (Some 121) 198 181)) (Wire 1 (Tap 330097 60 (Some 59) 119 290)) _ 0
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) eq_refl ltac:(vm_compute;reflexivity) X),T.
 change (cut (cut (word st 330061) 121 1) 0 1=Field 330097 (121-62)).
 rewrite WalkPhase.nested by lia. exact (stored 121 ltac:(lia)).
Qed.
Lemma top120:Field 330064 0=Field 330097 (120-62).
Proof.
 pose proof (RobFlags.bit_at _ _ H _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ports))))))) as X.
 rewrite (PtwRefill.pass _ _ H U 330064 221 703 160023 381723 330062 1 1127 217 187 0
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
 rewrite (through _ _ H 330062 217 187 (tap_expr 1 pending) (Wire 1 (Tap 330061 122 (Some 120) 198 181)) (Wire 1 (Tap 330076 1 None 129 884)) _ 0
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate) eq_refl ltac:(vm_compute;reflexivity) X),T.
 change (cut (cut (word st 330061) 120 1) 0 1=Field 330097 (120-62)).
 rewrite WalkPhase.nested by lia. exact (stored 120 ltac:(lia)).
Qed.
Lemma final i:100<=i<122 -> cut (val st final_bus) i 1=Field 330097 (i-62).
Proof.
 intro I. cbn [val width final_bus]. split_bits.
 - exact (middle i ltac:(lia)).
 - replace i with 120 by lia. exact top120.
 - replace i with 121 by lia. exact top121.
Qed.
End Logic.
End PipelineFetchBus.
