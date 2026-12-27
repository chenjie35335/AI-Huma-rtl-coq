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
Module PipelineDiagLoadRead.
Import PipelineDiagLoadPins PipelineLoadHeldMmLlcDispatch.
Local Opaque ExLoadArray.base ExLoadArray.item.
Lemma read init env s k b n (L:DutTrace.legal init env s k) (I:(6<=b<10)%nat):
 let st:=fst(s k) in let q:=addr st b in
 PipelineLoadPfFlags.fault st b=true -> word st (id(rob b))=Z.of_nat n ->
 0<=q<64 /\ NpcDeepLdAg.sent st q=true /\ LdOwnerRead.index st q=Z.of_nat n /\
 word st (id(outp b))=PipelineLoadPaVa.current st q.
Proof.
 intros st q F E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (bank _ _ _ _ _ L I) as (Q&Data&Port). fold st q in Q,Data.
 destruct (table b I) as (W&Left&Right&Reply&Rob&Fault&A&B&C&D&T&V&Y&Z&X&Fire&Eq).
 pose proof (tap_bit _ _ H _ _ _ T) as Load.
 pose proof (good_tap _ _ H 1 _ ltac:(lia) X) as Fx.
 rewrite Eq in F. unfold flag in F. rewrite (choose d st H _ _ _ 1 _ _ _ _ _ 0 Fault ltac:(lia) Load Fx ltac:(split;[lia|reflexivity])) in F.
 destruct (flag st (id(ld b))) eqn:LD;[|discriminate F]. apply Z.eqb_eq in F.
 split;[exact Q|]. split.
 - rewrite Fire in LD. exact (NpcDeepLdBound.route _ _ H _ Port LD).
 - pose proof (ExLoadArray.fields _ Q) as Layout. unfold ExLoadArray.layout in Layout.
   rewrite !andb_true_iff in Layout. destruct Layout as [[[[[[[[Index _] _] _] _] VA] _] _] _].
   split.
   + rewrite (choose d st H _ _ _ 7 _ _ _ _ _ _ Rob ltac:(lia) Load
      (good_tap _ _ H 7 _ ltac:(lia) Z) (PhysicalPc.get _ _ H _ _ _ _ D)) in E.
     change (bitSlice (word st (id(datareg b))) 178 (178+7)=Z.of_nat n) in E.
     rewrite Data,(ExLoadArray.field_value _ _ 178 14 7 7 Q Index ltac:(lia) ltac:(lia)) in E. exact E.
   + pose proof (good_tap _ _ H 32 _ ltac:(lia) Y) as Vy.
     pose proof (proj2 Fx) as Sel. rewrite F in Sel.
     rewrite (choose d st H _ _ _ 32 _ _ _ _ _ _ W ltac:(lia) (tap_bit _ _ H _ _ _ V)
       (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Left)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Right))).
     rewrite (choose d st H _ _ _ 32 _ _ _ _ _ _ Left ltac:(lia) Load Vy (PhysicalPc.get _ _ H _ _ _ _ A)).
     rewrite (choose d st H _ _ _ 32 _ _ _ _ _ _ Right ltac:(lia) Load
       (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Reply)) (PhysicalPc.get _ _ H _ _ _ _ B)).
     rewrite (choose d st H _ _ _ 32 _ _ _ true _ _ Reply ltac:(lia) Sel Vy (PhysicalPc.get _ _ H _ _ _ _ C)).
     destruct (flag st (id(side b)));change (bitSlice (word st (id(datareg b))) 103 (103+32)=PipelineLoadPaVa.current st q);
     rewrite Data,(ExLoadArray.field_value _ _ 103 21 32 32 Q VA ltac:(lia) ltac:(lia));reflexivity.
Qed.
End PipelineDiagLoadRead.
