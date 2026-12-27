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
Module PipelineDataPerm.
Import PipelineDataBypassConsumed PipelineDataPermTable.
Definition packet st i:=PipelineDataPermLeaf.permit (record st i) (effective st false) (word st 235490) (Nat.leb 4 i).
Theorem cache init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in NpcDeepStaTlbMode.direct st=false -> valid st i ->
 flag st (id(PtwDport.bypass(chan i)))=false -> packet st i.
Proof.
 intros st M V B.
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 destruct (read _ _ _ H U I M V B) as (C&q&Q&W&G&Z).
 pose proof (PipelineDataPermChosen.choice _ _ _ H U I M V C) as A.
 destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q W) as (t&Y&R&_&_&D).
 pose proof (PipelineDataPermHistory.sync _ _ _ _ _ _ L Q W Y) as N. fold st in N,D.
 unfold packet. rewrite Z,D. rewrite G,N in A.
 destruct t as [|t];[pose proof (proj1 Y);lia|].
 pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(pose proof (proj1 Y);lia)) as T.
 apply (PipelineDataPermLeaf.packet _ _ _ _ _ _ _ T);[|exact A].
 exact (proj1 (NpcDeepStaTlbFill.written _ _ _ _ _ T R (proj1 (proj2 Y)))).
Qed.
End PipelineDataPerm.
