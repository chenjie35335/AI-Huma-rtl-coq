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
Module PipelineSyncPfSc.
Import ExLoadMux ExLoadSteps ExLoadAudit ExLoadOrigin WbRobLanes PipelineLoadPfPort PipelineSyncPfFold.
Lemma clear_bit d st o p i a j h b u w :
 observed d st ->
 row_at cells p i=Some (eqn o (VExprCond (node a) (RV.lit 1 0) (node b))) ->
 located j h a 1 -> located u w b 1 -> flag st a=true -> flag st o=false.
Proof.
 intros H D A B F.
 pose proof (tap_bit d st H _ _ _ A) as Z. rewrite F in Z.
 pose proof (LoadLogic.mux d st H _ _ _ 1 _ _ _ true 0 _ D ltac:(lia) Z
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get d st H _ _ _ _ B)) as W.
 apply (ReadRoute.bit_value d st o false). exact (proj2 W).
Qed.
Lemma cleared d st k c:observed d st -> (6<=k<10)%nat -> In c ExLoadPaths.channels ->
 id(address (lane k))=id(ExLoadMux.out(rob c)) -> flag st (id(ld c))=true -> store st k=false.
Proof.
 intros H K C J X.
 assert (G:id(ld c)=nth (k-6)%nat [95506;95508;95510;95512] 0).
 { assert (k=6%nat \/ k=7%nat \/ k=8%nat \/ k=9%nat) as [->|[->|[->| ->]]] by lia;
   destruct C as [<-|[<-|[<-|[<-|[]]]]];first [reflexivity|discriminate J]. }
 rewrite G in X.
 assert (k=6%nat \/ k=7%nat \/ k=8%nat \/ k=9%nat) as [->|[->|[->| ->]]] by lia.
 - exact (clear_bit d st 282592 440 570 95506 298 1088 282568 436 929 H ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X).
 - exact (clear_bit d st 282565 440 566 95508 298 1089 282541 436 922 H ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X).
 - exact (clear_bit d st 282538 440 562 95510 298 1090 282517 436 915 H ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X).
 - exact (clear_bit d st 282514 440 558 95512 298 1091 282491 436 908 H ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) X).
Qed.
Theorem disabled init env s j n k: DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 -> (6<=k<10)%nat ->
 let st:=fst(s j) in flag st (id(pulse(lane k)))=true ->
 word st (id(address(lane k)))=Z.of_nat n -> store st k=false.
Proof.
 intros L N J On K st F W.
 pose proof (NpcDeepLdIqNoSc.excluded _ _ _ _ n L N J On) as No.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (A0:In (lane k) lanes).
 { unfold lane. apply nth_In. change (k-6<4)%nat. lia. }
 destruct (PipelineLoadPfClaim.connected _ A0) as (x&p&c&R&C&a&b&f&g&u&P).
 destruct (PipelineLoadPfClaim.selected _ _ _ _ _ _ _ _ _ _ _ H P F) as [V D].
 apply (cleared d st k c H K C (proj1 (proj2 P))).
 destruct (flag st (id(ld c))) eqn:Y;[reflexivity|].
 exfalso. apply No. exists c.
 destruct (proj1 (Forall_forall _ _) (ExLoadPaths.on_trace _ _ _ _ L) _ C) as (A&_&_&_&_&Q).
 fold st in Q,A,V. rewrite (proj1 (proj2 P)),Q in W. rewrite A in V. unfold active in V. unfold select in W.
 rewrite Y in V,W. cbn [orb] in V. rewrite V in W. auto.
Qed.
End PipelineSyncPfSc.
