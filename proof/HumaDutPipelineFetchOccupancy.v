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
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextValid.
From Huma Require Import HumaDutPipelineFetchPending HumaDutPipelineFetchPicked.
Module PipelineFetchOccupancy.
Definition one p f r:= negb ((p&&f)||(p&&r)||(f&&r)).
Definition unique st:=one (flag st 271563) (flag st 271560) (flag st 271565)=true.
Definition busy st:=flag st 271563 || flag st 271560 || flag st 271565.
Lemma transfer p f r sel push req consume:
 let take:=req && negb (p||f) in let valid:=p||take in
 let pn:=valid && negb sel in let fn:=(f||sel)&&negb push in
 let rn:=push||(r&&negb (req||consume)) in
 one p f r=true -> (sel=true -> valid=true) ->
 (push=true -> f=true \/ sel=true) -> (consume=true -> r=true) ->
 (p||f||r=true -> req=false) ->
 one pn fn rn=true /\ (pn||fn||rn=true ->
 take=true \/ (p||f||r=true /\ consume=false)).
Proof.
 destruct p,f,r,sel,push,req,consume;cbv;intros;intuition discriminate.
Qed.
Lemma wires d st:observed d st ->
 flag st 177429=(flag st 329871 && negb (flag st 271563||flag st 271560)) /\
 flag st 177430=(flag st 271563||flag st 177429) /\
 released st itlb=(flag st 329871||flag st 160116) /\
 (cancelled st itlb=false -> flag st 160117=false).
Proof.
 intro H.
 pose proof (tap_bit _ _ H 271563 874 311 ltac:(vm_compute;auto)) as P.
 pose proof (tap_bit _ _ H 329871 391 750 ltac:(vm_compute;auto)) as R.
 pose proof (lor _ _ H 177428 15 260 (node 271563) (node 271560) _ _
  ltac:(vm_compute;reflexivity) P (tap_bit _ _ H 271560 874 308 ltac:(vm_compute;auto))) as B.
 pose proof (invert _ _ H 177449 66 24 (node 177428) _ ltac:(vm_compute;reflexivity) B) as I.
 split;[exact (ReadRoute.bit_value _ _ _ _ (land _ _ H 177429 393 172 (node 329871) (node 177449) _ _ ltac:(vm_compute;reflexivity) R I))|].
 split;[exact (ReadRoute.bit_value _ _ _ _ (lor _ _ H 177430 400 30 (node 271563) (node 177429) _ _ ltac:(vm_compute;reflexivity) P (tap_bit _ _ H 177429 393 172 ltac:(vm_compute;auto))))|].
 split;[exact (ReadRoute.bit_value _ _ _ _ (lor _ _ H 109502 400 27 (node 329871) (node 160116) _ _ ltac:(vm_compute;reflexivity) R (tap_bit _ _ H 160116 393 170 ltac:(vm_compute;auto))))|].
 change (flag st 160127=false -> flag st 160117=false).
 pose proof (ReadRoute.bit_value _ _ _ _ (lor _ _ H 160127 96 136 (node 160117) (node 260610) _ _ ltac:(vm_compute;reflexivity)
 (tap_bit _ _ H 160117 57 320 ltac:(vm_compute;auto)) (tap_bit _ _ H 260610 866 47 ltac:(vm_compute;auto)))) as Q.
 rewrite Q,orb_false_iff. tauto.
Qed.
End PipelineFetchOccupancy.
