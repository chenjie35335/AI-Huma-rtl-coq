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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentDirection
 HumaDutPipelineFrontDirection HumaDutPipelineAdjacentRank HumaDutNpcDeepJalWriteHistory
 HumaDutNpcDeepJalRead HumaDutMatchFtqOrigin.
From Huma Require Import HumaDutPipelineAdjacentBlock HumaDutPipelineAdjacentSeam HumaDutNpcDeepPorts.
From Huma Require Import HumaDutPipelineAdjacentBase HumaDutPipelineAdjacentHit.
From Huma Require Import HumaDutPipelineAdjacentAcross HumaDutPipelineAdjacentOrigin
 HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalIbRank HumaDutNpcDeepJalIbOrigin.
From Huma Require Import HumaDutPipelineAdjacentForecast HumaDutPipelineAdjacentEnd
 HumaDutPipelineAdjacentPlain HumaDutPipelineAdjacentCorrection HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineAdjacentFlow HumaDutPipelineFrontSeq.
From Huma Require Import HumaDutPipelineAdjacentFetch HumaDutNpcDeepJalFifoLane
 HumaDutNpcDeepJalFifoBase HumaDutFetchOrder HumaDutFrontOrder HumaDutFaCount
 HumaDutRankAligned HumaDutPipelineOrder HumaDutNpcDeepJalFaLive.
From Huma Require Import HumaDutPipelineAdjacentLaunch HumaDutPipelineFrontFirst
 HumaDutPipelineFrontRefetch HumaDutPipelineAdjacentLaunchGate HumaDutNpcDeepJalFaShape
 HumaDutPipelineAdjacentConsume HumaDutMatchDecodeBus HumaDutIqCount HumaDutPtabCount HumaDutFrontCount.
From Huma Require Import HumaDutPipelineAdjacentRefetch HumaDutPipelineAdjacentSequence
 HumaDutPipelineFrontAdjacent HumaDutPipelineFrontPush HumaDutPipelineFrontBpuOrder
 HumaDutPipelineFrontPrediction HumaDutNpcDeepJalFaLaunch HumaDutPtabFlow.
From Huma Require Import HumaDutFrontIq.
Module PipelineAdjacentContinuity.
Import MatchFtqRead PipelineAdjacentBase MatchFront MatchDecodeBus PipelineAdjacentFlow.
Section Delivery.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j w:nat).
Let st:=cycle s j.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis Limit:(w<=j)%nat.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Variable addr:Z.
Lemma unchanged h k t p r b v q:
 FrontPacket.path env s w addr h k t p ->
 FrontPacket.path env s j (ftq st i) r b v q ->
 (k<b)%nat -> (forall a,(k<a<b)%nat -> IqCount.take (cycle s a)=false) ->
 (forall a,(k<=a<b)%nat -> powered (env a)=true) ->
 (forall a,(k<a<=b)%nat -> PtabCount.clear (cycle s a)=false) ->
 flag (cycle s k) 173009=false -> NpcDeepJalRead.pc_at st (ftq st i) 0=word (cycle s k) 277363.
Proof.
 intros P Q B T W C D.
 destruct (PipelineFrontPush.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Limit P Q B T W C)
   as (Order&Idle&Power&Run).
 destruct (PipelineAdjacentLaunch.issued _ _ _ _ L i I _ _ _ _ Q) as (u&Y&_&_&_&Z).
 destruct P as (_&K&_&_&_&_&_&X). destruct Q as (_&V&Pos&_&_&_&_&G).
 destruct (NpcDeepJalFaLaunch.pushed _ _ _ X) as [_ M].
 destruct (NpcDeepJalFaLaunch.pushed _ _ _ G) as [J H].
 pose proof (WbRobRetained.prefix _ _ _ _ q L ltac:(lia)) as Lq.
 destruct (NpcDeepJalFaLaunch.sent _ _ _ _ Lq Pos H) as (w0&Y'&_&E).
 rewrite Y in Y'. injection Y' as <-.
 rewrite (PipelineFrontPrediction.target _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) X D).
 exact (eq_trans Z (eq_trans (eq_sym E) (PipelineFrontBpuOrder.pair _ _ _ _ _ Lq Order M H Idle Power Run))).
Qed.
Theorem deliver h k t p r b v q:
 FrontPacket.path env s w addr h k t p ->
 FrontPacket.path env s j (ftq st i) r b v q ->
 PipelineFrontAdjacent.gap env s h r ->
 NpcDeepJalRead.pc_at st (ftq st i) 0=word (cycle s k) 277363.
Proof.
 intros P Q D.
 destruct (PipelineFrontAdjacent.link _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Limit P Q D) as (B&T&W).

 assert (Power:forall a,(k<=a<b)%nat -> powered (env a)=true) by (intros a E;exact (proj1 (W a E))).
 destruct (flag (cycle s k) 173009) eqn:M.
 - pose proof (proj2 (proj2 (W k ltac:(lia)))) as C. rewrite Nat.eqb_refl in C.
   pose proof (proj1 (proj2 (W k ltac:(lia)))) as V.
   assert (J:(S k<b)%nat).
   { destruct (Nat.eq_dec (S k) b) as [E|E];[|lia]. subst b.
     pose proof (proj1 (proj2 Q)) as Bound. destruct Q as (_&_&_&_&Alloc&_).
     pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as Lb.
     destruct (Frame.at_edge _ _ _ _ Lb) as [d H].
     pose proof (FrontIq.taken d (cycle s (S k)) H (FrontIq.issued _ _ _ _ Alloc)) as Take.
     rewrite <- (PtabFlow.synchronized d (cycle s (S k)) H) in Take. pose proof (proj1 (PtabFlow.permits _ Take)) as Z0. rewrite C in Z0. discriminate. }
   pose proof (PipelineAdjacentRefetch.after _ _ _ _ L i I k _ _ _ _ Q J C Power
      ltac:(intros;apply T;lia) ltac:(intros [|a] E;[lia|];rewrite (proj2 (proj2 (W a ltac:(lia)))),
      (proj2 (Nat.eqb_neq a k) ltac:(lia));reflexivity)) as Y.
   rewrite V in Y. exact Y.
 - refine (unchanged _ _ _ _ _ _ _ _ P Q B T Power _ M).
   intros [|a] E;[lia|]. rewrite (proj2 (proj2 (W a ltac:(lia)))),andb_false_r. reflexivity.
Qed.
End Delivery.
Section Continuity.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=cycle s j.
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Hypothesis F:ftq st i<>ftq st (S i).
Theorem frontend:redirect s j i=None -> base st i=NpcDeepJalRead.target st (ftq st i).
Proof.
 intro U.
 destruct (PipelineAdjacentForecast.packet _ _ _ _ L N i I R A) as (h&k&t&p&x&P&_&_&_&_&Z).
 destruct (PipelineAdjacentLaunch.second _ _ _ _ L N i I R A) as (r&b&v&q&Q).
 pose proof (PipelineAdjacentSequence.packets _ _ _ _ _ L N I R A F U h r
   (proj1 (proj2 (proj2 (proj2 P)))) (proj1 (proj2 (proj2 (proj2 Q))))) as D.
 refine (eq_trans _ (eq_sym Z)).
 exact (deliver _ _ _ _ j L (le_n j) (S i) ltac:(lia) _ _ _ _ _ _ _ _ _ P Q D).
Qed.
End Continuity.
(* A mismatch is possible only on the last sequential lane at a clipped
   cache-line boundary. Neither packet addresses nor targets are assumed. *)
Definition clipped (s:nat->IFF) j i:=let st:=cycle s j in
 rst st=true /\ active st (S i)=true /\ ftq st i<>ftq st (S i) /\
 redirect s j i=None /\ dir st i=false /\ 60<cur st i mod 64.
Lemma offset st i:PipelineAdjacentFetch.tail_offset st i=0 <->
 ~(dir st i=false /\ 60<cur st i mod 64).
Proof.
 unfold PipelineAdjacentFetch.tail_offset.
 destruct (dir st i);[intuition discriminate|].
 destruct (cur st i mod 64<=?60) eqn:B;[apply Z.leb_le in B;intuition lia|].
 apply Z.leb_gt in B.
 pose proof (Z.div_mod (cur st i) 64 ltac:(lia)).
 pose proof (Z.div_mod (cur st i) 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound (cur st i) 64 ltac:(lia)). intuition lia.
Qed.
Theorem reduce init env s j:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 forall i,(i<7)%nat -> (PipelineAdjacent.link s j i <-> ~clipped s j i).
Proof.
 intros L N i I. rewrite (PipelineAdjacentFetch.reduce _ _ _ _ L N i I).
 unfold PipelineAdjacentFetch.check,PipelineAdjacentFetch.address,clipped. cbv zeta.
 set (st:=fst (s j)). change (cycle s j) with st.
 split.
 - intros H (R&A&F&U&D&B). specialize (H R A F). rewrite U in H.
   pose proof (frontend _ _ _ _ L N i I R A F U) as T.
   change (base st i=NpcDeepJalRead.target st (ftq st i)) in T.
   apply (proj1 (offset st i) ltac:(lia)). auto.
 - intros H R A F. destruct (redirect s j i) as [x|] eqn:U.
   + exact (PipelineAdjacentRefetch.backend _ _ _ _ L i I x N R A U).
   + assert (Z:PipelineAdjacentFetch.tail_offset st i=0).
     { apply (proj2 (offset _ _)). intros [D B]. apply H. repeat split;assumption. }
     rewrite Z,Z.add_0_r. exact (frontend _ _ _ _ L N i I R A F U).
Qed.
Theorem ports init env s j:DutTrace.legal init env s j -> StqFastTypeQNoA.rv32im s j ->
 forall i,(i<7)%nat -> (diagnostic (cycle s j) (73+i) <-> ~clipped s j i).
Proof.
 intros L N i I. exact (iff_trans (PipelineAdjacent.ports _ _ _ _ L N i I) (reduce _ _ _ _ L N i I)).
Qed.
End PipelineAdjacentContinuity.
