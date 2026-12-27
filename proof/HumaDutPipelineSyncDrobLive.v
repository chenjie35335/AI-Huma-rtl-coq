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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutArbKill HumaDutExLoadBits HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdIqRpKill HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutExLoadResponse HumaDutPipelineEpochStage HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Module PipelineSyncDrobLive.
Local Opaque NpcDeepLdGate.route NpcDeepLdCutPins.route.
Import ReadZero NpcDeepLdGate NpcDeepLdCutPins NpcDeepLdCut.
Lemma live init env s p q :
 DutTrace.legal init env s (S p) -> 0<=q<64 -> NpcDeepLdState.busy (fst(s p)) q=true -> LdOwnerUpdate.allocated (fst(s p)) q=false ->
 NpcDeepLdState.busy (fst(s(S p))) q=true ->
 flag (fst(s p)) (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=false.
Proof.
 intros L Q B A Y0.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q Y0)) as Y1.
 unfold NpcDeepLdState.busy in Y0.
 change (word (fst(s(S p))) (LdOwnerRead.ff q 24)=word (fst(s p)) (id (incoming q))) in Y1.
 rewrite Y1,(NpcDeepLdFlush.forward _ _ H _ Q) in Y0.
 set (st:=fst(s p)) in *.
 destruct (NpcDeepLdCutPins.valid q Q) as (U&V&W&Y&J&D&E&G&K&M&C&_&_&_&R&_).
 destruct (NpcDeepLdGate.valid _ Q) as (_&T&_&Hc&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&P).
 pose proof (blocked _ _ H _ _ _ _ _ _ R (width_of _ _ _ U) V W Y J) as Z0.
 pose proof (blocked _ _ H _ _ _ _ _ _ (width_of _ _ _ C) (width_of _ _ _ D) E G K M) as Z1.
 unfold NpcDeepLdState.busy in B.
 rewrite (disj4 _ _ H _ _ Hc U),T,B in Z0.
 rewrite (choose_value d st H q _ _ Q R C),A in Z1.
 destruct (NpcDeepLdFlush.alive_reset _ _ H _ Q) as (O&L1&N).
 destruct (NpcDeepLdGate.valid q Q) as (_&_&Ac&_&_&B0&_&_&E0&U0&_&_&_&D0&_).
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X0.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D0 X0 (tap_bit _ _ H _ _ _ B0))),Z0.
 match goal with |- ?X=false => destruct X eqn:Bad end;[|reflexivity].
 rewrite Z0,Bad in O. cbn [negb] in O.
 assert (Rp:NpcDeepLdFlush.replay st q=false).
 { destruct (NpcDeepLdFlush.replay st q) eqn:J0;[|reflexivity].
   pose proof (proj2 (NpcDeepLdFlush.replayed _ _ H _ Q J0)) as C0. congruence. }
 unfold NpcDeepLdFlush.value_in in Y0. rewrite Rp,N,O,andb_false_r,A in Y0.
 destruct (NpcDeepLdFlush.killed st q) eqn:K0;[discriminate|].
 pose proof (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 1 _ ltac:(lia) P
   (tap_bit _ _ H _ _ _ U0) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ E0)) as M0.
 rewrite Ac in M0. change (flag st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q)))) with (LdOwnerUpdate.allocated st q) in M0.
 rewrite A in M0.
 rewrite (disj4 _ _ H _ _ (width_of _ _ _ P) D),M0,Y0 in Z1. rewrite L1,Z1,Bad in K0. cbn [negb orb] in K0. congruence.
Qed.
End PipelineSyncDrobLive.
