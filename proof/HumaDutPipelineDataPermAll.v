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
From Huma Require Import HumaDutPipelineDataPermGate HumaDutPtwNextDChoice HumaDutPtwNextDSolve HumaDutPtwNextDrobCheck
 HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbReply
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepStaTlbPort HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepStaTlbLane
 HumaDutNpcDeepStaTlbMode HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepStaTlbOne HumaDutNpcDeepLoadTlbOne
 HumaDutNpcDeepStaTlbRows HumaDutNpcDeepLoadTlbRows
 HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident
 HumaDutNpcDeepStaTlbMerge HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepStaTlbCache HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepStaTlbHitWay HumaDutNpcDeepLoadTlbHitWay
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepLoadTlbChannel
 HumaDutNpcDeepStaTlbConsumed HumaDutNpcDeepLoadTlbConsumed
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepStaTlbBitmap HumaDutPtwNextDport HumaDutPtwNextDLayout
 HumaDutPipelineDataPermChosen HumaDutPipelineDataPermHistory HumaDutArbBus HumaDutResultCheck HumaDutNpcBankCheck.
From Huma Require Import HumaDutPipelineDataPermTable HumaDutPipelineDataPermLeaf HumaDutMatchPath
 HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbFill HumaDutExLoadMux HumaDutPipelineDataGap.
From Huma Require Import HumaDutNpcDeepLoadTlbForward HumaDutNpcDeepStaTlbForward HumaDutPipelineDataPermChain HumaDutStqDataReg.
From Huma Require Import HumaDutPipelineDataPermWalk HumaDutPipelineDataPermRefill HumaDutPipelineDataPerm HumaDutPtwNextDFlow.
Module PipelineDataPermAll.
Import PipelineDataPermGate PipelineDataBypassConsumed PipelineDataPermTable.
Definition accepted st i:=PtwValid.ready st PtwValid.data_c=true /\ record st i=PtwAligned.packet st false /\
 good_access (word st 271555) (effective st false) (word st 235490) (Nat.leb 4 i)=true.
Lemma Load d st i (H:observed d st) (U:routed d st) (I:(i<4)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:NpcDeepLoadTlbLane.valid st (NpcDeepLoadTlbLane.path_at i))
 (B:flag st (id(PtwDport.bypass(NpcDeepLoadTlbChannel.channel i)))=true):
 PtwValid.ready st PtwValid.data_c=true /\ NpcDeepLoadTlbChannel.record st i=PtwAligned.packet st false /\
 good_access (word st 271555) (effective st false) (word st 235490) false=true.
Proof.
 destruct (NpcDeepLoadTlbChannel.links _ I) as (T&_&_&_&A&F&D).
 split.
 { change (flag st 271556=true). destruct (flag st 271556) eqn:X;[reflexivity|].
   pose proof (proj1 (Forall_forall _ _) (proj2 (PtwDFlow.no_response _ _ H U X)) _ T) as W. congruence. }
 split.
 { unfold NpcDeepLoadTlbChannel.record. rewrite (PtwDport.drive _ _ _ H U T (NpcDeepLoadTlbChannel.enabled _ _ _ H I V M)).
   unfold PtwDport.payload. now rewrite B. }
 destruct (NpcDeepLoadTlbPort.cached st i) eqn:C.
 - rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))), (NpcDeepLoadTlbForward.inactive _ _ _ H U I C),orb_false_r in B.
   rewrite <- (PipelineDataPermRefill.Load.data _ _ _ H U I B).
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 0%nat H U ltac:(lia) M V C)|].
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 1%nat H U ltac:(lia) M V C)|].
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 2%nat H U ltac:(lia) M V C)|].
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 3%nat H U ltac:(lia) M V C)|]. lia.
 - exact (PipelineDataPermWalk.Load _ _ _ H U I M V C).
Qed.
Lemma Sta d st i (H:observed d st) (U:routed d st) (I:(i<3)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:NpcDeepStaTlbMode.valid st (NpcDeepStaTlbLane.path_at i))
 (B:flag st (id(PtwDport.bypass(NpcDeepStaTlbChannel.channel i)))=true):
 PtwValid.ready st PtwValid.data_c=true /\ NpcDeepStaTlbChannel.record st i=PtwAligned.packet st false /\
 good_access (word st 271555) (effective st false) (word st 235490) true=true.
Proof.
 destruct (NpcDeepStaTlbChannel.links _ I) as (T&_&_&_&A&F&D).
 split.
 { change (flag st 271556=true). destruct (flag st 271556) eqn:X;[reflexivity|].
   pose proof (proj1 (Forall_forall _ _) (proj2 (PtwDFlow.no_response _ _ H U X)) _ T) as W. congruence. }
 split.
 { unfold NpcDeepStaTlbChannel.record. rewrite (PtwDport.drive _ _ _ H U T (NpcDeepStaTlbChannel.enabled _ _ _ H I V M)).
   unfold PtwDport.payload. now rewrite B. }
 destruct (NpcDeepStaTlbPort.cached st i) eqn:C.
 - rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))), (NpcDeepStaTlbForward.inactive _ _ _ H U I C),orb_false_r in B.
   rewrite <- (PipelineDataPermRefill.Sta.data _ _ _ H U I B).
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 4%nat H U ltac:(lia) M V C)|].
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 5%nat H U ltac:(lia) M V C)|].
   destruct i;[exact (PipelineDataPermChosen.choice _ _ 6%nat H U ltac:(lia) M V C)|]. lia.
 - exact (PipelineDataPermWalk.Sta _ _ _ H U I M V C).
Qed.
Lemma bypass d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (M:NpcDeepStaTlbMode.direct st=false) (V:valid st i)
 (B:flag st (id(PtwDport.bypass(chan i)))=true):accepted st i.
Proof.
 destruct i;[exact (Load _ _ 0%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Load _ _ 1%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Load _ _ 2%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Load _ _ 3%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Sta _ _ 0%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Sta _ _ 1%nat H U ltac:(lia) M V B)|].
 destruct i;[exact (Sta _ _ 2%nat H U ltac:(lia) M V B)|]. lia.
Qed.
Theorem packet init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in NpcDeepStaTlbMode.direct st=false -> valid st i -> PipelineDataPerm.packet st i.
Proof.
 intros st M V.
 destruct (flag st (id(PtwDport.bypass(chan i)))) eqn:B;[|exact (PipelineDataPerm.cache _ _ _ _ _ L K I M V B)].
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 destruct (bypass _ _ _ H U I M V B) as [R [Z G]].
 unfold PipelineDataPerm.packet,st. rewrite Z. destruct k as [|k];[lia|].
 exact (PipelineDataPermLeaf.packet _ _ _ _ _ _ _ L R G).
Qed.
End PipelineDataPermAll.
