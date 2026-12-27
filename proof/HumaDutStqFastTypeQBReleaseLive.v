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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutNpcDeepTagRelay HumaDutNpcDeepRelay HumaDutStqFastTypeQBClear HumaDutCapture HumaDutStqFastTypeQCutTag.
From Huma Require Import HumaDutStqFastTypeQBReleasePins HumaDutRobDoneExecute HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutCsrIrq HumaDutReadRoute HumaDutRetire HumaDutStqFastTypeQBKeep.
From Huma Require Import HumaDutStqFastTypeQBReleaseSrc HumaDutNpcDeepTagHeld HumaDutNpcDeepTagClaim HumaDutNpcDeepTagMarked HumaDutNpcDeepTagStep HumaDutNpcDeepJointLaunch HumaDutNpcDeepJointAll HumaDutNpcDeepJointAlive HumaDutNpcDeepJointWait HumaDutNpcDeepJointBlock HumaDutNpcDeepJointRedirect HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait HumaDutNpcDeepLifeGiven HumaDutNpcDeepPickAssignment HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBTagReplay HumaDutRobDoneIssue HumaDutRobDoneIssueData HumaDutRobDoneLaunch HumaDutRobDoneHistory HumaDutRobDonePacket HumaDutArbBus HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQBReleaseEvent HumaDutNpcDeepTagFeedback HumaDutNpcDeepMaskBase HumaDutNpcDeepMaskFeedback HumaDutNpcDeepTagQueue HumaDutWbRobRetained HumaDutStqFastTypeQBUnited HumaDutRobDoneGrant HumaDutArbKill.
Module StqFastTypeQBReleaseLive.
Import StqFastTypeQBReleasePins StqFastTypeQBReleaseEvent NpcDeepMaskBase StqFastTypeQBUnited.
Section Controls.
Import NpcDeepMaskFeedback.
Lemma selected d st l : observed d st -> flag st (done l)=true ->
 flag st 236994=true -> Z.land (pick st 32 (deps (lane l))) (word st 165934)=0.
Proof.
 intros H X R. destruct (cert l) as (P&A&B&C&F&U&V&W&Z).
 pose proof (ArbKill.conflict _ _ H _ _ _ P A B) as D.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) D) as C0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ F C0) as F0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ V (tap_bit _ _ H _ _ _ U) F0) as V0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Z V0 (tap_bit _ _ H _ _ _ W)) as Z0.
 assert (E:flag st (done l)=flag st (id (v (lane l)))) by (destruct l;reflexivity).
 rewrite E,(ReadRoute.bit_value _ _ _ _ V0),R,andb_true_l,negb_involutive,!andb_true_iff,Z.eqb_eq in X. tauto.
Qed.
End Controls.
Lemma running d st (H:observed d st) l : flag st (done l)=true -> flag st 89879=false.
Proof.
  pose proof (RobGrant.logical_not _ _ H 53168 288 67 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))) as N.
  destruct l.
  - pose proof (CsrIrq.land d st H 53163 295 58 236673 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236673 849 701 ltac:(vm_compute;auto))
      N) as A.
    pose proof (CsrIrq.land d st H 53166 296 114 53163 53165 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53165 110 396 ltac:(vm_compute;auto))) as C.
    change (flag st 53166=true -> flag st 89879=false).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff,negb_true_iff. tauto.
  - pose proof (CsrIrq.land d st H 53141 295 57 236644 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236644 849 672 ltac:(vm_compute;auto))
      N) as A.
    pose proof (CsrIrq.land d st H 53144 296 113 53141 53143 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53143 110 395 ltac:(vm_compute;auto))) as C.
    change (flag st 53144=true -> flag st 89879=false).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff,negb_true_iff. tauto.
Qed.
Theorem survived init env s k l :
 DutTrace.legal init env s (S(S k)) -> RobHistory.redirects env s (S(S k)) ->
 grants env s (S(S k)) -> NpcDeepJointAlive.windows env s k ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 flag (fst(s(S k))) (done l)=true ->
 let n:=Z.to_nat (RobIssueData.source (fst(s k)) l) in NpcDeepLifeWait.survives (fst(s(S k))) n.
Proof.
 intros L D G W R C n.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 refine (retain _ _ n _ H _ (selected _ _ l H C)).
 intros F x T.
 assert (A:NpcDeepJointAll.recovery s k).
 { intros p B. exact (NpcDeepTagQueue.queue init env s p
   (WbRobRetained.prefix _ _ _ _ p L ltac:(lia)) ltac:(intros a Y;apply D;lia) ltac:(intros a Y;apply G;lia)). }
 destruct (StqFastTypeQBReleaseSrc.recent _ _ _ _ _ P C) as [Power I].
 destruct (NpcDeepTagClaim.issue _ _ _ _ _ P W A (NpcDeepJointRedirect.active env k Power) I)
   as (t&m&V&Br&Y&U).
 assert (B:(S(S t)<=k)%nat) by (destruct Y as [i [[B _] _]];lia).
 destruct (NpcDeepTagMarked.marked init env s (S k) (S t) n m L D (G (S k) ltac:(lia)) R
  ltac:(lia) V U F x T) as [Dep Cleared].
 set (b:=label (fst(s(S k)))).
 assert (K:0<=b<32) by exact (proj1 (PhysicalPc.get d _ H 236989 5 849 1017 ltac:(vm_compute;auto))).
 pose proof (proj2 (NpcDeepTagHeld.read init env s t k m l b (DutEdge.previous _ _ _ _ P)
   K (proj1 V) Br Y) ltac:(split;[exact Dep|intros r J;apply Cleared;lia])) as Z.
 assert (E:pick (fst(s(S k))) 32 (NpcDeepMaskFeedback.deps (NpcDeepMaskFeedback.lane l))=
  NpcDeepTagRelay.deps (fst(s(S k))) l) by (destruct l;reflexivity).
 unfold StqFastTypeQBBirth.label in Cleared. unfold label in b. fold b in Cleared. rewrite E,(proj2 (StqFastTypeQBReleaseEvent.feedback _ _ _ _ _ _ P C K)),Z,(Cleared k ltac:(lia)). reflexivity.
Qed.
Theorem continuous start env s h t m l k :
 DutTrace.legal start env s (S(S h)) -> RobHistory.redirects env s (S(S h)) ->
 grants env s (S(S h)) -> NpcDeepJointAlive.windows env s h ->
 NpcDeepJointAll.recovery s h -> DutTrace.signal (env (S(S h))) reset_n_id 1 1 ->
 delivery env s (S(S h)) k h t m l ->
 StqFastTypeQBBirth.branch env s (S(S h)) (Z.to_nat (RobIssueData.source (fst(s h)) l)) (S t) m.
Proof.
 intros L D G W A R [_ [[Y [I C]] [_ [P [_ [B T]]]]]].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 B) as V. destruct (proj1 (proj2 B) h ltac:(lia)) as [Power [_ [N Live]]].
 destruct (Frame.at_edge _ _ _ _ J) as [d H].
 pose proof (running _ _ H l C) as F.
 pose proof (NpcDeepJointRedirect.active env (S h) P) as K.
 destruct (NpcDeepJointWait.pending _ _ _ _ l J W A (NpcDeepJointRedirect.active env h Power) I) as (_ & _ & _ & Wait).
 assert (Run:NpcDeepLifeWindow.running env s (S h)) by exact (conj K F).
 split;[|exact T]. apply (RobHistory.extend _ _ _ _ _ B P F).
 - split;[exact N|]. exact (NpcDeepLifeWindow.advance _ _ _ _ _ L Run Live
    (NpcDeepLifeWait.retained _ _ _ _ _ L Run (NpcDeepJointRedirect.active env _ R)
      (survived _ _ _ _ _ L D G W P C) Wait)).
 - exact (NpcDeepLifeWindow.occupied _ _ _ _ _ L ltac:(lia) Live N).
Qed.
End StqFastTypeQBReleaseLive.
