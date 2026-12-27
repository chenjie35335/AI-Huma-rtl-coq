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
From Huma Require Import HumaDutPipelineFetchBus.
Module PipelineFetchHold.
Import PipelineFetchInvariant PipelineFetchVpnEdge.
Import PipelineVpnRefill.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation F := (flag st).
Local Notation Field k i := (field_at st k i).


Hypothesis C0:F 160117=false.
Hypothesis A0:PipelineFetchInvariant.active st.
Hypothesis N0:F 160116=false.
Lemma start:cut (word st 159371) 59 1=1 /\ cut (word st 159371) 58 1=1 /\ cut (word st 159371) 38 20=word st 262132.
Proof.
 destruct (PipelineFetchInitial.restored _ _ H C0) as (P&Q&R).
 destruct A0 as [X Y]. unfold flag in X,Y. apply Z.eqb_eq in X,Y. rewrite P,Q,X,Y. auto.
Qed.
Lemma latch_field i:100<=i<122 -> cut (val st latch) i 1=Field 159371 (i-62).
Proof.
 intro I. change (cut (parts (parts (word st 159371) (val st early) 60 1) (val st client) 61 61) i 1=Field 159371 (i-62)).
 split_bits. replace (i-61-1) with (i-62) by lia. reflexivity.
Qed.
Lemma last i:100<=i<122 -> F 160081=false -> F 160082=false -> F 160083=false -> F 160114=true ->
 Field 330096 i=Field 159371 (i-62).
Proof.
 intros I A B C D. destruct ports as (La & _ & _ & _ & _ & T & _).
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as X.
 rewrite (through _ _ H 330096 246 138 (node 160023) latch final_bus _ i
    ltac:(vm_compute;reflexivity) La T eq_refl ltac:(vm_compute;reflexivity) X).
 destruct (F 160023) eqn:Z0;[exact (latch_field _ I)|].
 destruct (PipelineFetchInitial.current _ _ H C0) as (Y&P&Q).
 destruct A0 as [E G]. rewrite E in P,Q. apply Z.eqb_eq in G. rewrite G in P.
 assert (J:(pick st 1 pending=?1)=true) by (apply Z.eqb_eq;exact P).
 pose proof N0 as N. rewrite (PipelineFetchConsume.release _ _ H C0) in N.
 pose proof (PipelineFetchConsume.silent _ _ H U N A B C D Z0 J) as K.
 rewrite (PipelineFetchBus.final _ _ H U X J K i I).
 destruct start as (L&M&R).
 destruct (Z.eq_dec i 121) as [->|];[exact (eq_trans Y (eq_sym L))|].
 destruct (Z.eq_dec i 120) as [->|];[exact (eq_trans P (eq_sym M))|].
 pose proof (f_equal (fun v=>cut v (i-100) 1) (eq_trans Q (eq_sym R))) as W. cbv beta in W.
 rewrite !WalkPhase.nested in W by lia. replace (38+(i-100)) with (i-62) in W by lia. exact W.
Qed.
Lemma allow i:100<=i<122 -> Field 329872 i=Field 159371 (i-62).
Proof.
 intro I.
  pose proof (tap_bit _ _ H 160081 360 596 ltac:(vm_compute;auto)) as A.
  pose proof (tap_bit _ _ H 160082 360 597 ltac:(vm_compute;auto)) as B.
  pose proof (tap_bit _ _ H 160083 360 598 ltac:(vm_compute;auto)) as C.
  rewrite (PtwRefill.guard _ _ H 329872 391 751 160081 360 596 latch 329864 389 155 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160081) eqn:?;[exact (latch_field _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329864 389 155 160081 381581 329863 122 985 387 271 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.guard _ _ H 329863 387 271 160082 360 597 latch 329849 385 4 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160082) eqn:?;[exact (latch_field _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329849 385 4 160081 381573 329848 122 977 383 842 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329848 383 842 160082 381572 329847 122 976 381 664 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.guard _ _ H 329847 381 664 160083 360 598 latch 329731 380 517 i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) (proj1 ports) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  destruct (F 160083) eqn:?;[exact (latch_field _ I)|].
  rewrite (PtwRefill.pass _ _ H U 329731 380 517 160081 381494 329730 122 898 378 367 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (PtwRefill.pass _ _ H U 329730 378 367 160082 381493 329729 122 897 365 299 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) B).
  rewrite (PtwRefill.pass _ _ H U 329729 365 299 160083 381492 329728 122 896 361 3 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  rewrite (through _ _ H 329728 361 3 (node 160114) (Wire 122 (Tap 330096 122 None 246 138)) latch _ i
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;repeat split) (proj1 ports) eq_refl
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto))).
  destruct (F 160114) eqn:?;[apply last;assumption|exact (latch_field _ I)].
Qed.
Lemma hold:sent st /\ cut (payload st) 38 20=word st 262132.
Proof.
 destruct start as (A&B&D). unfold sent,payload. rewrite !WalkPhase.nested by lia.
 split;[split;[exact (eq_trans (allow 121 ltac:(lia)) A)|exact (eq_trans (allow 120 ltac:(lia)) B)]|].
 rewrite <-D. apply (PtwPpn.equal _ _ 20 ltac:(lia)).
 - exact (bitSlice_bounds 100 120 (word st 329872)).
 - exact (bitSlice_bounds 38 58 (word st 159371)).
 - intros i I. rewrite !WalkPhase.nested by lia.
   pose proof (allow (100+i) ltac:(lia)) as Q. replace (100+i-62) with (38+i) in Q by lia. exact Q.
Qed.
End Logic.
End PipelineFetchHold.
