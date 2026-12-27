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
From Huma Require Import HumaDutPipelineDataDeniedGate HumaDutPipelineDataDeniedLeaf HumaDutPipelineDataDeniedTable HumaDutPipelineDataDeniedTree HumaDutPipelineDataDeniedWalk HumaDutPtwNextLanes HumaDutPipelineDataBypassSignals.
From Huma Require Import HumaDutPipelineDataDeniedAccess HumaDutPipelineDataPermAll HumaDutNpcDeepStaTlbSv32.
Module PipelineDataDenied.
Import PipelineDataBypassConsumed PipelineDataPermTable PipelineDataPermChosen.
Theorem packet init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in StqStaMode.direct st=false -> PipelineDataDeniedPulse.fault st i ->
 ~PipelineDataPerm.packet st i.
Proof.
 intros st M F P.
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 pose proof (PipelineDataDeniedAccess.result _ _ _ H U I M F) as A.
 pose proof (proj2 (PipelineDataDeniedPulse.fire_eq _ _ _ H I) (or_intror F)) as V.
 unfold PipelineDataPerm.packet in P.
 destruct (flag st (id(PtwDport.bypass(chan i)))) eqn:B.
 - assert (C:In (chan i) PtwDport.channels) by (apply nth_In;exact I).
   pose proof (PipelineDataDeniedTable.enabled _ _ _ H U I M V) as E.
   unfold record in P. rewrite (PtwDport.drive _ _ _ H U C E) in P.
   unfold PtwDport.payload in P. rewrite B in P.
   assert (R:PtwValid.ready st PtwValid.data_c=true).
   { change (flag st 271556=true). destruct (flag st 271556) eqn:X;[reflexivity|].
     pose proof (proj1 (Forall_forall _ _) (proj2 (PtwDFlow.no_response _ _ H U X)) _ C) as W. congruence. }
   destruct k as [|t];[lia|].
   destruct (PipelineDataDeniedLeaf.packet _ _ _ _ _ _ _ L R P) as [G Z]. fold st in G,Z.
   destruct (cached st i) eqn:D.
   + rewrite (PipelineDataDeniedAccess.refill _ _ _ H U I D B) in A. congruence.
   + destruct A;congruence.
 - destruct (PipelineDataDeniedTable.read _ _ _ H U I M V B) as (C&q&Q&W&G&Z).
   rewrite C,G in A.
   destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q W) as (t&Y&R&_&_&D).
   pose proof (PipelineDataPermHistory.sync _ _ _ _ _ _ L Q W Y) as N. fold st in N,D.
   rewrite Z,D in P. rewrite N in A.
   destruct t as [|t];[pose proof (proj1 Y);lia|].
   pose proof (MatchPath.earlier _ _ _ _ (S t) L ltac:(pose proof (proj1 Y);lia)) as T.
   pose proof (proj1 (NpcDeepStaTlbFill.written _ _ _ _ _ T R (proj1 (proj2 Y)))) as Ready.
   pose proof (proj2 (PipelineDataDeniedLeaf.packet _ _ _ _ _ _ _ T Ready P)). congruence.
Qed.
Theorem sent init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in StqStaMode.direct st=false -> PipelineDataBypassSignals.sent st i ->
 ~valid st i -> ~PipelineDataPerm.packet st i.
Proof.
 intros st M F V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (packet _ _ _ _ _ L K I M (PipelineDataDeniedPulse.sent _ _ _ H I F V)).
Qed.
Theorem exact_port init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in StqStaMode.direct st=false -> PipelineDataBypassSignals.sent st i ->
 (PipelineDataPerm.packet st i <-> valid st i).
Proof.
 intros st M F. split.
 - intro P. assert (Dec:valid st i \/ ~valid st i).
   { unfold valid. destruct (Nat.ltb i 4).
     - unfold NpcDeepLoadTlbLane.valid. destruct (flag _ _);intuition discriminate.
     - unfold NpcDeepStaTlbMode.valid. destruct (StqWrite.flag_of _ _);intuition discriminate. }
   destruct Dec as [V|V];[exact V|exact (False_rect _ (sent _ _ _ _ _ L K I M F V P))].
 - apply (PipelineDataPermAll.packet _ _ _ _ _ L K I).
   rewrite NpcDeepStaTlbSv32.mode. exact M.
Qed.
End PipelineDataDenied.
