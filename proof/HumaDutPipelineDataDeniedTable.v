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
From Huma Require Import HumaDutPipelineDataDeniedPulse HumaDutPipelineDrobPulse HumaDutPipelineDrobStaPkt HumaDutPipelineDrobLoadPkt
 HumaDutStqStaMode HumaDutPtwNextDCache HumaDutPtwNextDCacheRows HumaDutPtwNextDLayout.
Module PipelineDataDeniedTable.
Import PipelineDataBypassConsumed PipelineDataPermGate PipelineDataPermPins PipelineDataPermChosen PipelineDataPermTable.
Definition fire st i:=flag st (id(PipelineDrobPulse.fire(PipelineDrobPulse.row i)))=true.
Lemma enabled d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (M:StqStaMode.direct st=false) (V:fire st i) :
 flag st (id(PtwDport.enabled(chan i)))=true.
Proof.
 destruct i;[exact (proj1 (PipelineDrobLoadPkt.live_port _ _ 0%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobLoadPkt.live_port _ _ 1%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobLoadPkt.live_port _ _ 2%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobLoadPkt.live_port _ _ 3%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobStaPkt.live_port _ _ 0%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobStaPkt.live_port _ _ 1%nat H U ltac:(lia) M V))|].
 destruct i;[exact (proj1 (PipelineDrobStaPkt.live_port _ _ 2%nat H U ltac:(lia) M V))|]. lia.
Qed.
Lemma read d st i (H:observed d st) (U:routed d st) (I:(i<7)%nat)
 (M:StqStaMode.direct st=false) (V:fire st i)
 (B:flag st (id(PtwDport.bypass(chan i)))=false):
 cached st i=true /\ exists q,0<=q<64 /\ NpcDeepStaTlbBitmap.present st q=true /\
 flags st (lane i)=PipelineDataPermHistory.perms st q /\ record st i=PtwDLayout.read st q.
Proof.
 unfold fire in V. unfold cached,bank. destruct (Nat.ltb i 4) eqn:D.
 - apply Nat.ltb_lt in D.
   set (j:=i) in *. pose proof D as J.
   assert (Eq:chan j=NpcDeepLoadTlbChannel.channel j) by (clear - J;do 4 (destruct j;[reflexivity|]);lia).
   unfold record. rewrite Eq in B |- *.
   destruct (NpcDeepLoadTlbChannel.links j J) as (_&_&_&_&A&F&G).
   pose proof B as B1.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B1.
   apply orb_false_iff in B1 as [R N].
   assert (C:NpcDeepLoadTlbPort.cached st j=true).
   { destruct (NpcDeepLoadTlbPort.cached st j) eqn:X;[reflexivity|].
     pose proof (proj2 (PipelineDrobLoadPkt.live_port _ _ _ H U J M V) X). congruence. }
   split;[exact C|].
   destruct (NpcDeepLoadTlbHitWay.exists_way _ _ _ H J C R) as (_&q&Q&W).
   destruct (NpcDeepLoadTlbCache.list_at _ J) as (xs&Y&L).
   assert (Sel:PtwDCache.selected st (NpcDeepLoadTlbOne.out j) xs=Some q).
   { apply (NpcDeepLoadTlbCache.at_way _ _ _ _ _ H J Q W).
     - rewrite L,<-in_rev. unfold PtwDLayout.ways. apply in_map_iff. exists (Z.to_nat q).
       split;[lia|apply in_seq;lia].
     - intros p G0. rewrite L,<-in_rev in G0. unfold PtwDLayout.ways in G0.
       apply in_map_iff in G0 as (a&<-&G0). apply in_seq in G0;lia. }
   assert (Z:word st (id(PtwDport.result (NpcDeepLoadTlbChannel.channel j)))=PtwDLayout.read st q).
   { pose proof (proj1 (PipelineDrobLoadPkt.live_port _ _ _ H U J M V)) as En.
     pose proof (proj1 (NpcDeepLoadTlbChannel.links _ J)) as Ch.
     rewrite (PtwDport.drive _ _ _ H U Ch En). unfold PtwDport.payload.
     rewrite B,(PtwDCache.lookup _ _ H U _ _ _ Ch (PtwDCacheRows.verified _ _ _ Y) En B),Sel. reflexivity. }
   exists q. refine (conj Q (conj (NpcDeepLoadTlbResident.current _ _ _ _ H J Q W) (conj _ Z))).
   assert (K:id(xl(lane j))=NpcDeepLoadTlbSv32.xlat j) by (clear - J;do 4 (destruct j;[reflexivity|]);lia).
   unfold flags. rewrite K,(proj1 (NpcDeepLoadTlbHitWay.exists_way _ _ _ H J C R)),(NpcDeepLoadTlbMerge.read _ _ H _ J _ Q W).
   exact (pack _ _ _ H Q).
 - apply Nat.ltb_ge in D.
   set (j:=(i-4)%nat) in *. assert (J:(j<3)%nat) by (unfold j;lia). assert (E:i=(4+j)%nat) by (unfold j;lia). rewrite E in B,V|-*.
   assert (Eq:chan (4+j)%nat=NpcDeepStaTlbChannel.channel j) by (clear - J;do 3 (destruct j;[reflexivity|]);lia).
   unfold record. rewrite Eq in B |- *.
   destruct (NpcDeepStaTlbChannel.links j J) as (_&_&_&_&A&F&G).
   pose proof B as B1.
   rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B1.
   apply orb_false_iff in B1 as [R N].
   assert (C:NpcDeepStaTlbPort.cached st j=true).
   { destruct (NpcDeepStaTlbPort.cached st j) eqn:X;[reflexivity|].
     pose proof (proj2 (PipelineDrobStaPkt.live_port _ _ _ H U J M V) X). congruence. }
   split;[exact C|].
   destruct (NpcDeepStaTlbHitWay.exists_way _ _ _ H J C R) as (_&q&Q&W).
   destruct (NpcDeepStaTlbCache.list_at _ J) as (xs&Y&L).
   assert (Sel:PtwDCache.selected st (NpcDeepStaTlbOne.out j) xs=Some q).
   { apply (NpcDeepStaTlbCache.at_way _ _ _ _ _ H J Q W).
     - rewrite L,<-in_rev. unfold PtwDLayout.ways. apply in_map_iff. exists (Z.to_nat q).
       split;[lia|apply in_seq;lia].
     - intros p G0. rewrite L,<-in_rev in G0. unfold PtwDLayout.ways in G0.
       apply in_map_iff in G0 as (a&<-&G0). apply in_seq in G0;lia. }
   assert (Z:word st (id(PtwDport.result (NpcDeepStaTlbChannel.channel j)))=PtwDLayout.read st q).
   { pose proof (proj1 (PipelineDrobStaPkt.live_port _ _ _ H U J M V)) as En.
     pose proof (proj1 (NpcDeepStaTlbChannel.links _ J)) as Ch.
     rewrite (PtwDport.drive _ _ _ H U Ch En). unfold PtwDport.payload.
     rewrite B,(PtwDCache.lookup _ _ H U _ _ _ Ch (PtwDCacheRows.verified _ _ _ Y) En B),Sel. reflexivity. }
   exists q. refine (conj Q (conj (NpcDeepStaTlbResident.current _ _ _ _ H J Q W) (conj _ Z))).
   assert (K:id(xl(lane (4+j)%nat))=NpcDeepStaTlbSv32.xlat j) by (clear - J;do 3 (destruct j;[reflexivity|]);lia).
   unfold flags. rewrite K,(proj1 (NpcDeepStaTlbHitWay.exists_way _ _ _ H J C R)),(NpcDeepStaTlbMerge.read _ _ H _ J _ Q W).
   exact (pack _ _ _ H Q).
Qed.
End PipelineDataDeniedTable.
