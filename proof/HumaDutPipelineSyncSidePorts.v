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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadResolve HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlags HumaDutWbRobLanes HumaDutWbRobLoadFire HumaDutWbRobLoadRows HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobMask HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutPipelineLoadPfPort HumaDutNpcDeepPartSource HumaDutPipelineLoadAgStay.
From Huma Require Import HumaDutPipelineSyncPfFold HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqNoSc HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineSyncPfSc HumaDutStq HumaDutStqFastTypeQBFRead HumaDutStqFastTypeQBFRegister HumaDutStqFastTypeQPulse.
From Huma Require Import HumaDutPipelineSyncPfPorts HumaDutPipelineSyncSideFold.
Module PipelineSyncSidePorts.
Import WbRobRest WbRobLanes PipelineLoadPfPort PipelineSyncPfPorts PipelineSyncSideFold PipelineLoadPfCheck.
Section Side.
Variable ld:bool.
Lemma clear init env s j n:
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 -> (n<128)%nat ->
 let st:=fst(s j) in (ld=true -> loads st n) -> (ld=false -> ~StqFastTypeQBFRegister.memory st n) ->
 quiet ld st (suffix (WbRobEdge.entry n)).
Proof.
 intros L N J On Bound st Lo So u I P.
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) table n ltac:(apply in_seq;lia)) u I) as T.
 unfold check_lane in T. set (k:=tag u) in *. cbv zeta in T.
 destruct (Nat.eqb_spec k O);[rewrite e;destruct ld;reflexivity|].
 destruct (Nat.ltb_spec k 10) as [K|K].
 - rewrite andb_true_iff,Nat.leb_le,Z.eqb_eq in T. destruct T as [B M].
   destruct (connected _ _ (conj B K) M) as [_ [A D]].
   destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
   pose proof (WbRobLoadRows.member _ _ Bound I) as W. unfold checked in W. rewrite D in W. destruct W as [V F].
   destruct (WbRobLoadFire.valid u) as [_ [X U]].
   rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ F
     (tap_bit d st H _ _ _ U) (WbRobLoadFire.compare _ _ H _ _ _ V X Bound))),A,andb_true_iff,Z.eqb_eq in P.
   destruct ld;[exact (Lo eq_refl k (conj B K) (proj1 P) (proj2 P))|
      exact (PipelineSyncPfSc.disabled _ _ _ _ n k L N J On (conj B K) (proj1 P) (proj2 P))].
 - rewrite andb_true_iff,Nat.ltb_lt,Z.eqb_eq in T. destruct T as [B M]. rewrite M in P.
   destruct ld;[assert (k=10%nat \/ k=11%nat \/ k=12%nat) as [->|[->| ->]] by lia;reflexivity|].
   assert (Y:StqFastTypeQBFRead.received st (k-10)=false).
   { apply not_true_iff_false. intro R. apply (So eq_refl). exists (k-10)%nat. split;[lia|auto]. }
   unfold st in Y. rewrite <- (StqFastTypeQBFRead.fault _ _ _ _ (k-10)%nat L ltac:(lia)) in Y.
   assert (k=10%nat \/ k=11%nat \/ k=12%nat) as [->|[->| ->]] by lia;exact Y.
Qed.
End Side.
End PipelineSyncSidePorts.

