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
From Huma Require Import HumaDutPtwNextControl HumaDutPtwNextTags HumaDutPtwNextClass.
Import PtwControl PtwTags PtwClass.
From Huma Require Import HumaDutPtwNextPayload HumaDutMatchFtqLogic.
From Huma Require HumaWalkPte HumaPtw.
Import PtwPayload.
From Huma Require Import HumaDutPtwNextResult.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextAccess.
Import PtwAccess.
From Coq Require Import btauto.Btauto.
From Huma Require Import HumaDutPtwNextData HumaDutPtwNextDPaths HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDataPermPins.
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPipelineDataGap HumaDutPtwNextObserved.
From Huma Require Import HumaDutPtwNextLanes HumaDutNpcDeepLoadTlbLive HumaDutNpcDeepStaTlbLive
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepStaTlbMode HumaDutPtwNextDFlow.
Module PipelineDataPermWalk.
Import PtwData PipelineDataPermGate.
Lemma test d st store l : observed d st -> route store l -> flag st (id(fault l))=false ->
 good_access (word st 271555) (effective st false) (word st 235490) store=true.
Proof.
  intros H (A & B & C & D & F & G & I & J & K & T & U & V) P.
  destruct (common _ _ H) as (NU & NS & NA & ND).
  assert (R:located 8 903 93916 2) by (vm_compute;auto).
  pose proof (zero _ _ H _ _ _ _ _ _ A R) as Z0.
  pose proof (land _ _ H _ _ _ _ _ _ _ B Z0 NU) as Y.
  pose proof (lor _ _ H _ _ _ _ _ _ _ C (initial_denial _ _ H store) Y) as X.
  pose proof (equal _ _ H _ _ _ 2 (node 93916) (RV.lit 2 1) _ 1 D
    (PhysicalPc.get _ _ H _ _ _ _ R) ltac:(split;[lia|reflexivity])) as E.
  pose proof (land _ _ H _ _ _ _ _ _ _ F E (perm _ _ H 4 ltac:(lia))) as SU.
  pose proof (land _ _ H _ _ _ _ _ _ _ G SU NS) as S0.
  pose proof (lor _ _ H _ _ _ _ _ _ _ I X S0) as X1.
  pose proof (lor _ _ H _ _ _ _ _ _ _ J X1 NA) as X2.
  pose proof (tap_bit _ _ H 271550 874 298 ltac:(vm_compute;auto)) as Fail.
  unfold good_access,reject0. rewrite <- (privilege _ _ H).
  destruct store.
  - pose proof (lor _ _ H _ _ _ _ _ _ _ K X2 ND) as X3.
    pose proof (invert _ _ H _ _ _ _ _ T X3) as AL.
    pose proof (invert _ _ H _ _ _ _ _ U AL) as FL.
    rewrite (ReadRoute.bit_value _ _ _ _ (lor _ _ H _ _ _ _ _ _ _ V Fail FL)) in P.
    apply orb_false_iff in P as [_ P]. apply negb_false_iff in P.
    unfold aux,p,mxr,sum in P;cbn [andb] in P|-*;try rewrite orb_false_r;exact P.
  - pose proof (invert _ _ H _ _ _ _ _ T X2) as AL.
    pose proof (invert _ _ H _ _ _ _ _ U AL) as FL.
    rewrite (ReadRoute.bit_value _ _ _ _ (lor _ _ H _ _ _ _ _ _ _ V Fail FL)) in P.
    apply orb_false_iff in P as [_ P]. apply negb_false_iff in P.
    unfold aux,p,mxr,sum in P;cbn [andb] in P|-*;try rewrite orb_false_r;exact P.
Qed.
Lemma policy d st store k :
 observed d st -> In k (PtwLanes.ids store) -> flag st k=false ->
 good_access (word st 271555) (effective st false) (word st 235490) store=true.
Proof.
 intros H I. destruct (PtwLanes.wiring store) as [E W]. rewrite <-E in I.
 destruct (proj1 (in_map_iff _ _ _) I) as [l [<- L]].
 exact (test _ _ _ _ H (proj1 (Forall_forall _ _) W l L)).
Qed.
Lemma Load d st i (H:observed d st) (U:routed d st) (I:(i<4)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:NpcDeepLoadTlbLane.valid st (NpcDeepLoadTlbLane.path_at i))
 (C:NpcDeepLoadTlbPort.cached st i=false):
 good_access (word st 271555) (effective st false) (word st 235490) false=true.
Proof.
 pose proof (NpcDeepLoadTlbAlive.agree_walk _ _ _ H U I V M C) as W.
 destruct (NpcDeepLoadTlbLive.gates _ I) as (_&_&_&_&A).
 refine (policy _ _ _ _ H _ (PtwDFlow.low _ _ (proj1 (A _ W)))).
 clear - I. do 4 (destruct i;[cbn [PtwLanes.ids In];auto|]);lia.
Qed.
Lemma Sta d st i (H:observed d st) (U:routed d st) (I:(i<3)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:NpcDeepStaTlbMode.valid st (NpcDeepStaTlbLane.path_at i))
 (C:NpcDeepStaTlbPort.cached st i=false):
 good_access (word st 271555) (effective st false) (word st 235490) true=true.
Proof.
 pose proof (NpcDeepStaTlbAlive.agree_walk _ _ _ H U I V M C) as W.
 destruct (NpcDeepStaTlbLive.gates _ I) as (_&_&_&_&A).
 refine (policy _ _ _ _ H _ (PtwDFlow.low _ _ (proj1 (A _ W)))).
 clear - I. do 3 (destruct i;[cbn [PtwLanes.ids In];auto|]);lia.
Qed.
End PipelineDataPermWalk.
