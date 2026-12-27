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
From Huma Require Import HumaDutStqFastTypeQBReleaseLive HumaDutStqFastTypeQBReleasePins.
Module StqFastTypeQBPaidBit.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBFire StqFastTypeQBReleasePins RobExecute.
Lemma clears start env s j k l :
 DutTrace.legal start env s (S j) -> 0<=k<32 -> DutTrace.signal (env j) reset_n_id 1 1 ->
 flag (fst (s j)) (done l)=true -> NpcDeepTagRelay.label (fst (s j)) l=k ->
 StqFastTypeQBClear.cleared (fst (s (S j))) k=true.
Proof.
 intros L K P C X. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ ltac:(exact (ltac:(vm_compute;repeat constructor;discriminate):
  Capture.ff 32 (Tap 236992 32 None 849 1020) (Tap 330701 32 None 315 294)))) as Y.
 set (st:=fst (s j)).
 change (word (fst (s (S j))) 236992=word st 330701) in Y.
 pose proof (DutEdge.previous _ _ _ _ L) as J. destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 unfold StqFastTypeQBClear.cleared . rewrite Y,(MatchDecodeBus.mask f st 330701 315 294 32 (node 158912) _ _ B R
   ltac:(vm_compute;reflexivity) ltac:(lia) (PhysicalPc.get _ _ B 158912 32 309 7 ltac:(vm_compute;auto))) .
 rewrite (StqFastTypeQBKeep.power _ P).
 pose proof (relay f st (ReadZero.L 53548 306 218) 32 (either (node 53546) (node 53547)) _
   B ltac:(lia) ltac:(vm_compute;reflexivity) (disjunction _ _ _ _ _ _ _ (gate B false) (gate B true))) as V.
 pose proof (drive f st B (ReadZero.L 158912 309 7) 32 (both (node 53548) (dup32 (node 158911))) _
   ltac:(lia) ltac:(vm_compute;reflexivity)
   (conjunction _ _ _ _ _ _ _ V (fill32 (node 158911) (flag st 158911) (RobHead.bg f st _ _ (tap_bit f st B 158911 288 206 ltac:(vm_compute;auto))))) k K) as E.
 change (Z.testbit (word st 158912) k=(finished st false k || finished st true k) && flag st 158911) in E.
 pose proof (gate_neg f st B 158911 288 206 89879 _ ltac:(vm_compute;reflexivity)
    (tap_bit f st B 89879 287 110 ltac:(vm_compute;auto))) as G.
 rewrite E,(ReadRoute.bit_value _ _ _ _ G),(StqFastTypeQBReleaseLive.running _ _ B l C),andb_true_r.
 apply orb_true_iff. assert (Fin:finished st l k=true) by (unfold finished;fold st in C,X;rewrite C,X,Z.eqb_refl;reflexivity).
 destruct l;[right|left];exact Fin.
Qed.
End StqFastTypeQBPaidBit.
