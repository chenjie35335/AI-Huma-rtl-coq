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
Module PipelineDataPermRefill.
Module Load.
Import NpcDeepLoadTlbChannel NpcDeepLoadTlbHitWay.
Lemma data d st i:observed d st -> routed d st -> (i<4)%nat ->
 flag st (id(refill i))=true ->
 let x:=word st (NpcDeepLoadTlbSv32.xlat i) in bitSlice x 0 8=word st 271555.
Proof.
 intros H U I R x. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[_ _] _] D] E] F].
 apply NpcBankCheck.drive_ok in D. apply NpcBankCheck.width_ok in E. apply NpcBankCheck.bus_ok in F.
 pose proof (ArbBus.evaluate _ _ _ H F) as G0.
 assert (F0:ArbBus.width (incoming i)=29) by (unfold incoming;destruct (Nat.eqb _ _);reflexivity). rewrite F0 in G0.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 assert (B:x=ArbBus.val st (incoming i)).
 { unfold x. rewrite <-X. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ true _ _ D ltac:(lia) Z0
     G0 (PhysicalPc.get _ _ H _ _ _ _ E))). }
 destruct i as [|i].
 { rewrite B. exact (ArbBus.slice _ _ _ 0 8 (Some (Tap 271555 8 None 874 303)) H F ltac:(lia) ltac:(lia) ltac:(change (0+8<=29);lia) eq_refl). }
 change (x=StqWrite.cut (word st (id(refill_data (Datatypes.S i)))) 1 29) in B.
 change (StqWrite.cut x 0 8=word st 271555).
 rewrite B,StqDataReg.nested by lia.
 destruct i as [|[|[|i]]];try lia;[exact (PipelineDataPermChain.field _ _ 0%nat H U ltac:(lia))|exact (PipelineDataPermChain.field _ _ 1%nat H U ltac:(lia))|exact (PipelineDataPermChain.field _ _ 2%nat H U ltac:(lia))].
Qed.
End Load.
Module Sta.
Import NpcDeepStaTlbChannel NpcDeepStaTlbHitWay.
Lemma data d st i:observed d st -> routed d st -> (i<3)%nat ->
 flag st (id(refill i))=true ->
 let x:=word st (NpcDeepStaTlbSv32.xlat i) in bitSlice x 0 8=word st 271555.
Proof.
 intros H U I R x. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[_ _] _] D] E] F].
 apply NpcBankCheck.drive_ok in D. apply NpcBankCheck.width_ok in E,F.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 assert (B:x=StqWrite.cut (word st (id(refill_data i))) 1 29).
 { unfold x. rewrite <-X. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ true _ _ D ltac:(lia) Z0
     (good_tap _ _ H 29 (raw i) ltac:(lia) ltac:(split;[exact F|cbn [raw Bus.offset Bus.size];lia])) (PhysicalPc.get _ _ H _ _ _ _ E))). }
 change (StqWrite.cut x 0 8=word st 271555).
 rewrite B,StqDataReg.nested by lia.
 destruct i as [|[|[|i]]];try lia;[exact (PipelineDataPermChain.field _ _ 3%nat H U ltac:(lia))|exact (PipelineDataPermChain.field _ _ 4%nat H U ltac:(lia))|exact (PipelineDataPermChain.field _ _ 5%nat H U ltac:(lia))].
Qed.
End Sta.
End PipelineDataPermRefill.
