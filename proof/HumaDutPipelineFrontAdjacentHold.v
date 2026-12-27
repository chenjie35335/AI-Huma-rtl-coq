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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchF2BEdge HumaDutMatchF2BRead HumaDutMatchFtqEdge
 HumaDutIqCount HumaDutIqOccupied HumaDutPtabCount HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied
 HumaDutFrontFlow HumaDutFrontCarryValid HumaDutCacheFlush HumaDutPipelineWriteEmpty HumaDutFrontIq
 HumaDutWalkNextIqLookup HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbAgeTail
 HumaDutNpcDeepJalIbAgeNext HumaDutRobDoneEnqueue HumaDutRobDoneTally.
Import MatchFront MatchDecodeBus FrontCount.

From Huma Require Import HumaDutResult HumaDutPipelineFrontAdjacentQueue HumaDutPipelineFrontSeqCounter HumaDutNpcDeepJalIbAgeCapacity.
Module PipelineFrontAdjacentHold.
Import PipelineFrontAdjacentQueue NpcDeepJalIbRank NpcDeepJalIbAgeLive.
Lemma zero d st:observed d st -> flag st 159120=true ->
 StqWrite.cut (NpcDeepJalIqGroup.source st) (264+0) 1=1.
Proof.
 intros H E. rewrite (PipelineFrontPrefix.bit_value _ _ H 0 ltac:(lia)),E.
 change (Z.b2z (flag st (WalkGroup.other O))=1). rewrite (PipelineFrontPrefix.enabled _ _ H O ltac:(lia)). destruct (flag st 159123);[reflexivity|].
 change (Z.b2z (negb (bitSlice (word st (WalkLine.idx O)) 4 5 =? 1))=1).
 rewrite (WalkLine.index_value _ _ H O ltac:(lia)),bitSlice_alt by lia. unfold bitSlice'.
 pose proof (proj1 (good_tap _ _ H 4 WalkLine.pc ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate))) as P.
 change (Z.b2z (negb ((pick st 4 WalkLine.pc+0)/16 mod 2 =? 1))=1).
 rewrite Z.div_small by lia. reflexivity.
Qed.
Lemma fresh init env s j : DutTrace.legal init env s j -> (0<j)%nat -> emit (cycle s j)=true ->
 on (cycle s j) O=true.
Proof.
 intros L J E. destruct (emitted _ _ _ _ L J E) as (k&T&K&F&_).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (granted d (cycle s j) H E) as [R C].
 change (flag (cycle s j) (NpcDeepJalIqKeep.lane 0)=true).
 rewrite (NpcDeepJalIqHeld.choice d (cycle s j) 0 H ltac:(lia)),R.
 change (flag (cycle s j) (NpcDeepJalIqStop.raw_valid 0)=true).
 rewrite (NpcDeepJalIqTruncate.raw d (cycle s j) H 0 ltac:(lia)).
 unfold emit in E. rewrite E. change (flag (cycle s j) (NpcDeepJalIqForward.delivered 0)=true). unfold flag. apply Z.eqb_eq.
 destruct k as [|k];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as P.
 pose proof F as X. unfold IqCount.take in X. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq in X.
 destruct (IqOccupied.head _ _ _ _ P (proj2 X)) as (t&W&Y).
 pose proof (WalkIqLookup.valid _ _ _ _ _ P Y) as G.
 rewrite (NpcDeepJalIqForward.accepted _ _ _ _ _ 0 L ltac:(lia) T).
 rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ P Y) by lia.
 pose proof (WalkIqOrigin.field _ _ _ _ (WalkIqRead.head (cycle s (S k))) t P) as O0.
 destruct (Frame.at_edge _ _ _ _ P) as [b Hk].
 specialize (O0 ltac:(exact (proj1 (PhysicalPc.get _ _ Hk 260608 4 866 45 ltac:(vm_compute;auto)))) Y).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t P ltac:(destruct O0;lia))) as [e U].
 exact (zero e _ U G).
Qed.
Definition stall_code:=Eval vm_compute in PipelineFrontSeqCounter.rhs 360 185.
Lemma stall d st:observed d st -> PhysicalGuard.read d st 158388 (negb (flag st 108053)).
Proof.
 intro H. apply (PipelineFrontSeqCounter.drive d st 158388 1 360 185 stall_code _ H ltac:(vm_compute;reflexivity)).
 pose proof (tap_bit _ _ H 108053 359 240 ltac:(vm_compute;auto)) as X.
 unfold ev,stall_code. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in X. rewrite X.
 destruct (flag st 108053);reflexivity.
Qed.
Lemma ready init env s a:DutTrace.legal init env s (S a) ->
 running env s a=true -> clear (cycle s (S a))=false /\
 MatchHold.ready (cycle s (S a))=flag (cycle s a) 108053.
Proof.
 intros L R. unfold running in R. rewrite andb_true_iff,negb_true_iff in R. destruct R as [Y C].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (NpcDeepJalIbAgeTail.normal _ _ H C) as [X Z].
 pose proof (CacheFlush.capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as F.
 pose proof (RobFlags.either d (cycle s a) H (Result.P 158387 288 204) (node 89879) (node 236994) _ _
  ltac:(vm_compute;reflexivity) (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto))
    (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as Q.
 pose proof (ReadRoute.bit_value _ _ _ _ Q) as B. cbn [Result.id] in B. fold (cycle s a) in B. rewrite Y,B in F. change (flag (cycle s a) 89879=false) in X. change (flag (cycle s a) 236994=false) in Z. rewrite X,Z in F. split;[exact F|].
 pose proof (CacheFlush.capture _ _ _ _ 260330 865 1271 331202 364 5 (node 158388) (fun st=>negb (flag st 108053))
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (stall d st G))) as W.
 destruct (Frame.at_edge _ _ _ _ L) as [e U].
 pose proof (RobGrant.logical_not e (cycle s (S a)) U 158740 14 104 260330 _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ U 260330 865 1271 ltac:(vm_compute;auto))) as M.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor e (cycle s (S a)) U 158741 57 316
   158740 260323 _ _ ltac:(vm_compute;reflexivity) M (clearing _ _ U))) as E.
 unfold MatchHold.ready,FrontCount.clear in *. rewrite E. change (negb (flag (cycle s (S a)) 260330) || flag (cycle s (S a)) 260323=flag (cycle s a) 108053).
 rewrite W,Y,F. destruct (flag (cycle s a) 108053);reflexivity.
Qed.

Lemma blocked init env s a b :
 DutTrace.legal init env s b -> (0<a<b)%nat -> emit (cycle s a)=true ->
 (forall k,(a<=k<b)%nat -> running env s k=true) ->
 (forall k,(a<=k<b)%nat -> NpcDeepJalIbAgePush.push (cycle s k)=0) ->
 MatchHold.ready (cycle s b)=false.
Proof.
 intros L B E R N.
 assert (Step:forall i,(a<=i<b)%nat -> on (cycle s i) O=true -> MatchHold.ready (cycle s (S i))=false).
 { intros i I V. rewrite (proj2 (ready _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S i) L ltac:(lia)) (R i I))).
   pose proof (N i I) as G. unfold NpcDeepJalIbAgePush.push in G.
   destruct (flag (cycle s i) 108053);[|reflexivity].
   pose proof (NpcDeepJalIbRank.strict _ O 8%nat ltac:(lia) V).
   change (0<NpcDeepJalIbRank.count (cycle s i) 8) in H. lia. }
 assert (V:forall u,(a<=u<b)%nat -> on (cycle s u) O=true).
 { intros u. induction u as [|u IH];[lia|]. intro U.
   destruct (Nat.eq_dec (S u) a) as [A|A].
   - rewrite A. exact (fresh _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) ltac:(lia) E).
   - specialize (IH ltac:(lia)).
     pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as P.
     destruct (Frame.at_edge _ _ _ _ P) as [d H].
     change (flag (cycle s (S u)) (NpcDeepJalIqKeep.lane 0)=true).
     rewrite (NpcDeepJalIqHeld.choice d (cycle s (S u)) 0 H ltac:(lia)),(Step u ltac:(lia) IH).
     specialize (R u ltac:(lia)). unfold running in R. apply andb_true_iff in R as [Y _].
     rewrite (NpcDeepJalIqHeld.stored _ _ _ _ 0 P ltac:(lia) Y). exact IH. }
 destruct b;[lia|apply Step;[lia|apply V;lia]].
Qed.
End PipelineFrontAdjacentHold.
