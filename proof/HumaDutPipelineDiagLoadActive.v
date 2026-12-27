From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutWbRobLanes HumaDutPipelineLoadPfFlags HumaDutPipelineLoadPfPort
 HumaDutExLoadObserver HumaDutExLoadFinal HumaDutExLoadResponse HumaDutExLoadQueue HumaDutExLoadArray
 HumaDutNpcDeepLdMask HumaDutNpcDeepLdBound HumaDutNpcDeepLdAg HumaDutPipelineLoadPaVa
 HumaDutLdOwnerRead HumaDutNpcDeepLdIqLsuFault HumaDutStqWrite HumaDutStore.
From Huma Require Import HumaDutPipelineDiagLoadPins HumaDutPipelineLoadHeldMmLlcDispatch.
From Huma Require Import HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqNoSc HumaDutStqFastTypeQPlain
 HumaDutExLoadMux HumaDutExLoadPaths HumaDutNpcDeepPartSource HumaDutNpcDeepLdIqLsuFaultBit HumaDutStq.
Module PipelineDiagLoadActive.
Import PipelineDiagLoadPins PipelineLoadHeldMmLlcDispatch.
Local Opaque ExLoadArray.base ExLoadArray.item.
Lemma link b c:(6<=b<10)%nat -> In c ExLoadPaths.channels ->
 id(rob b)=id(ExLoadMux.out (ExLoadMux.rob c)) -> id (ld b)=id(ExLoadMux.ld c).
Proof.
 intros I [<-|[<-|[<-|[<-|[]]]]];assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia;
 intro Eq;first [reflexivity|discriminate Eq].
Qed.
Lemma launched init env s k b n (L:DutTrace.legal init env s k) (NA:StqFastTypeQPlain.no_atomic s k)
 (K:(0<k)%nat) (Power:DutTrace.signal (env k) 2 1 1) (I:(6<=b<10)%nat):
 let st:=fst(s k) in flag st (id(WbRobLanes.pulse(PipelineLoadPfPort.lane b)))=true ->
 word st (id(rob b))=Z.of_nat n -> flag st (id(ld b))=true.
Proof.
 intros st V W.
 assert (Inn:In (PipelineLoadPfPort.lane b) WbRobLanes.lanes).
 { assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia;cbn;auto. }
 destruct (PipelineLoadPfClaim.connected _ Inn) as (x&p&c&R&C&a&y&f&g&u&P).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineLoadPfClaim.selected _ _ _ _ _ _ _ _ _ _ _ H P V) as [Y _].
 rewrite (link b c I C (proj1 (proj2 P))).
 destruct (flag st (id(ExLoadMux.ld c))) eqn:X;[reflexivity|].
 exfalso. apply (NpcDeepLdIqNoSc.excluded _ _ _ _ n L NA K Power).
 exists c. destruct (proj1 (Forall_forall _ _) (ExLoadPaths.on_trace _ _ _ _ L) _ C) as (A&_&_&_&_&Q).
 unfold rob in W. fold st in Y,A,Q. rewrite (proj1 (proj2 P)),Q in W. rewrite A in Y.
 unfold ExLoadMux.active in Y. unfold ExLoadMux.select in W. rewrite X in Y,W. cbn [orb] in Y. rewrite Y in W. auto.
Qed.
Lemma entry init env s k b n (L:DutTrace.legal init env s k) (NA:StqFastTypeQPlain.no_atomic s k)
 (K:(0<k)%nat) (Power:DutTrace.signal (env k) 2 1 1) (I:(6<=b<10)%nat):
 let st:=fst(s k) in let q:=addr st b in flag st (id(WbRobLanes.pulse(PipelineLoadPfPort.lane b)))=true ->
 word st (id(rob b))=Z.of_nat n ->
 0<=q<64 /\ NpcDeepLdAg.sent st q=true /\ LdOwnerRead.index st q=Z.of_nat n /\
 PipelineLoadPfFlags.fault st b=NpcDeepLdIqLsuFault.failed st q.
Proof.
 intros st q V E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (bank _ _ _ _ _ L I) as (Q&Data&Port). fold st q in Q,Data.
 destruct (table b I) as (_&_&_&_&Rob&Fault&_&_&_&D&T&_&_&Z&X&Fire&Eq).
 pose proof (tap_bit _ _ H _ _ _ T) as Load.
 pose proof (launched _ _ _ _ _ _ L NA K Power I V E) as LD. fold st in LD. rewrite LD in Load.
 split;[exact Q|]. split.
 - rewrite Fire in LD. exact (NpcDeepLdBound.route _ _ H _ Port LD).
 - pose proof (ExLoadArray.fields _ Q) as Layout. unfold ExLoadArray.layout in Layout.
   rewrite !andb_true_iff in Layout. destruct Layout as [[[[[[[[Index _] _] _] _] _] _] _] PF].
   split.
   + rewrite (choose d st H _ _ _ 7 _ _ _ _ _ _ Rob ltac:(lia) Load
      (good_tap _ _ H 7 _ ltac:(lia) Z) (PhysicalPc.get _ _ H _ _ _ _ D)) in E.
     change (bitSlice (word st (id(datareg b))) 178 (178+7)=Z.of_nat n) in E.
     rewrite Data,(ExLoadArray.field_value _ _ 178 14 7 7 Q Index ltac:(lia) ltac:(lia)) in E. exact E.
   + rewrite Eq. unfold flag. rewrite (choose d st H _ _ _ 1 _ _ _ _ _ 0 Fault ltac:(lia) Load
       (good_tap _ _ H 1 _ ltac:(lia) X) ltac:(split;[lia|reflexivity])).
     change ((bitSlice (word st (id(datareg b))) 68 69=?1)=NpcDeepLdIqLsuFault.failed st q).
     destruct (NpcDeepLdIqLsuFaultBit.latch _ Q) as [G W].
     assert (Loc:located (Stq.pg (NpcDeepLdIqLsuFaultBit.target q)) (Stq.ix (NpcDeepLdIqLsuFaultBit.target q)) (LdOwnerRead.ff q 10) 1)
       by (unfold located;rewrite W;auto).
     pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Loc)) as Bound.
     rewrite Data,(ExLoadArray.field_value _ _ 68 10 1 1 Q PF ltac:(lia) ltac:(lia)),Z.mod_small by exact Bound. reflexivity.
Qed.
End PipelineDiagLoadActive.
