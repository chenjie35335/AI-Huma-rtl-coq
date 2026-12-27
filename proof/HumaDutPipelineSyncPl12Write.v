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
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutNpcDeepLdCuts HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
From Huma Require Import HumaDutNpcDeepLdPickRoute HumaDutNpcDeepLdWrite HumaDutNpcDeepLdDirect.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdEval HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutStqFastTypeQPlain
 HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqRpTarget HumaDutNpcDeepLdIqRpUnique
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutPipelineAgState
 HumaDutPipelineLoadPaForward HumaDutPipelineEpoch HumaDutNpcDeepLdFlush
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutExLoadMux HumaDutExLoadAgUpdate
 HumaDutLdOwnerUpdate HumaDutPipelineSyncPl12Early HumaDutPipelineSyncPl12Select HumaDutPipelineSyncPl12Code.

From Huma Require Import HumaDutPipelineSyncPl12 HumaDutNpcDeepLdIqLsuPairs HumaDutPipelineOverlap HumaDutPipelineLoadLaunchSet
 HumaDutPipelineWriteL3 HumaDutPipelineWriteMux HumaDutPipelineWriteRows HumaDutPipelineWriteIndex
 HumaDutPipelineWriteMixed HumaDutPipelineWriteEvidence HumaDutPipelineWriteWinner HumaDutNpcDeepLdIqLsuValid
 HumaDutNpcDeepLdIqLsuPort HumaDutReclaim HumaDutArbBus HumaDutExMulCapture HumaDutStqWrite HumaDutNpcDeepLdWindow.
Module PipelineSyncPl12Write.
Import ReadZero NpcDeepLdEval NpcBankCheck.
Section Fast.
Import NpcDeepLdEligible.
Lemma ready d st q:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q=9 ->
 Z.testbit (ArbBus.val st direct) q=true.
Proof.
 intros H Q Y.
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T]. destruct (andb_prop _ _ X1) as [X2 W]. destruct (andb_prop _ _ X2) as [X3 K]. destruct (andb_prop _ _ X3) as [I J].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V. destruct (andb_prop _ _ V) as [V0 S]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 R]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 P]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 M]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 G]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 F]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 E]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 D]. clear V. rename V0 into V.
 destruct (andb_prop _ _ V) as [V0 C]. clear V. rename V0 into V.
 apply Z.eqb_eq in V. rename V into A.
 pose proof (status d st H (cur (route q)) (NpcDeepLdKeep.state st q) (width_ok _ _ _ C) ltac:(rewrite A;reflexivity)) as U.

 unfold test in E. apply drive_ok in E.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (fast (route q))) (ReadZero.page (fast (route q))) (idx (fast (route q)))) 4 _ _ _ 9 E U ltac:(split;[lia|reflexivity])) as D0.
 rewrite Y in D0. rewrite <-Reclaim.extract by lia.
 pose proof (ArbBus.slice d st direct q 1 _ H direct_ok ltac:(lia) ltac:(lia) ltac:(change (q+1<=64);lia) (field _ _ _ P)) as X0.
 unfold StqWrite.cut in X0. rewrite X0. exact (ReadRoute.bit_value _ _ _ _ D0).
Qed.
End Fast.
Section Selected.
Import NpcDeepLdIqLsuValid.
Lemma granted d st i q:observed d st -> (14<=i<18)%nat -> 0<=q<64 ->
 word st (PipelineWriteIndex.index i)=q -> PipelineWriteWinner.code st i=1 ->
 flag st (id (PipelineOverlap.lane q 0%nat))=true -> flag st (NpcDeepLdIqLsuHasData.selected i)=true.
Proof.
 intros H I Q Addr Code Live.
 pose proof (PipelineWriteMux.decode d st false i H I) as Dec.
 unfold PipelineWriteRows.route,PipelineWriteRows.addr in Dec. cbn [ExMulCapture.direct pick offset key] in Dec.
 assert (X:id (snd (fst (PipelineWriteIndex.route i)))=PipelineWriteIndex.index i).
 { assert (A0:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia. destruct A0 as [->|[->|[->| ->]]];reflexivity. }
 rewrite X,Addr,(proj1 (PipelineWriteMixed.aligned q Q)),Live in Dec.
 destruct (checked i I) as [(G&A&_&_&U&Y&_&V) P]. rewrite <-P.
   pose proof (logical _ _ H _ _ _ _ _ U (tap_bit _ _ H _ _ _ (width_of _ _ _ Y)) (tap_bit _ _ H _ _ _ G)) as Z.

   pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (request (line i))) (ReadZero.page (request (line i))) (idx (request (line i)))) 3 _ _ _ 1
      Y (good_tap _ _ H 3 (t (packet (line i)) 12 9) ltac:(lia) V) ltac:(split;[lia|reflexivity])) as M.
   cbn [Stq.id] in M.
   rewrite (ReadRoute.bit_value _ _ _ _ Z),(ReadRoute.bit_value _ _ _ _ M),Dec.
   apply Z.eqb_eq in Code. rewrite andb_true_r. exact Code.
Qed.
End Selected.
Section Write.
Import NpcDeepLdMask ExLoadQueue NpcDeepLdPickRoute NpcDeepLdBound.
Lemma direct d st i q:observed d st -> (14<=i<18)%nat -> 0<=q<64 ->
 flag st (94362+2*(Z.of_nat i-14))=true -> word st (NpcDeepLdIqLsuPort.bank_id i)=q ->
 NpcDeepLdKeep.writing st q=true.
Proof.
 intros H I Q Live Addr. rewrite (NpcDeepLdWrite.actual _ _ H _ Q). apply existsb_exists.
 assert (E:exists c, In c ports /\ id (live_in (data c))=94362+2*(Z.of_nat i-14) /\ id (first (data c))=NpcDeepLdIqLsuPort.bank_id i).
 { assert (A0:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
   destruct A0 as [->|[->|[->| ->]]];[exists c3|exists c2|exists c1|exists c0]. all:split;[cbn [ports In];tauto|split;reflexivity]. }
 destruct E as (c&J&K&B). exists c. split;[exact J|].
 destruct (outputs _ J) as (x&xs&U&_&W).
 pose proof (proj1 (Forall_forall _ _) NpcDeepLdPickRoute.cert _ W) as (_&_&_&Z0&_).
 pose proof (proj1 (Forall_forall _ _) NpcDeepLdMask.all _ J) as (_&V&_).
 unfold matched,ExLoadQueue.address.
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U
    (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ Z0)))),K,Live,B,Addr,Z.eqb_refl.
 reflexivity.
Qed.
End Write.
Import NpcDeepLdKeep NpcDeepLdIqLsuPairs.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i:nat) (q:Z).
Let st:=fst(s j).
Let aft:=fst(s(S j)).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis NA:StqFastTypeQPlain.no_atomic s (S j).
Hypothesis J:(1<j)%nat.
Hypothesis I:(14<=i<18)%nat.
Hypothesis Q:0<=q<64.
Hypothesis V:valid st i=true.
Hypothesis T:word st (NpcDeepLdIqLsuHasData.status i)=2.
Hypothesis A:address st i=q.
Hypothesis X:state st q<>0.

Theorem written:state aft q=9 -> writing aft q=true.
Proof.
 intro Y. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. fold st in H.
 destruct (Frame.at_edge _ _ _ _ L) as [e R]. fold aft in R.
 destruct (PipelineSyncPl12.packet _ _ _ _ _ _ L NA J I Q V T A X) as (S0&N&E).
 pose proof (PipelineSyncPl12Code.fault _ _ _ _ _ P I V T) as Code.
 destruct (PipelineSyncPl12Select.match_request _ _ _ _ H Q I V A N E Code S0) as [F G].
 pose proof A as A0. rewrite (PipelineWriteEvidence.location _ _ I) in A0.
 pose proof (granted d st i q H I Q A0 Code F) as Ch.
 pose proof (PipelineWriteIndex.sampled _ _ _ _ _ L I Ch) as Addr. fold st aft in Addr. rewrite A0 in Addr.
 apply (direct e aft i q R I Q);[|exact Addr].
 assert (B:NpcDeepLdWindow.present s q (S j)=true) by (change (negb (state aft q=?0)=true);rewrite Y;reflexivity).
 pose proof (proj2 (NpcDeepLdWindow.powered _ _ _ _ _ L Q B)) as Powered.
 unfold aft. rewrite (PipelineLoadLaunchSet.live _ _ _ _ _ L I). fold aft st.
 rewrite Addr,(PipelineLoadLaunchSet.issue _ _ _ H I).
 change (flag st (id (PipelineWriteL3.sel i))=true) in Ch.
 unfold PipelineLoadLaunchSet.ready. rewrite Ch,Powered,(ready _ _ _ R Q Y). reflexivity.
Qed.
End Run.
End PipelineSyncPl12Write.
