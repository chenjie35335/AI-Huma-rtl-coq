From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutExLoadQueue.
From Huma Require Import HumaDutNpcDeepLdMask.

Module PipelineLoadChannel.
From Huma Require Import HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadAgIssue HumaDutExLoadResolve
 HumaDutExLoadLast HumaDutExLoadObserver HumaDutNpcDeepLdIqLsuClean HumaDutLdOwnerRead.
Import ExLoadOrigin ExLoadResolve ExLoadAgIssue.
Local Opaque branches.
From Huma Require Import HumaDutExLoadPackets HumaDutExLoadPaths HumaDutExLoadMux HumaDutExLoadFinal
 HumaDutExLoadResponse HumaDutExLoadArray HumaDutReadZero HumaDutBus HumaDutLoadCore
 HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqLsuFaultBit HumaDutPc
 HumaDutCsrPathIqLoadTag HumaDutStateNextProducer HumaDutExLoadReplay HumaDutGuard HumaDutStq.
Import ExLoadMux Bus LoadLogic ReadZero.
Definition deps st q:=word st (LdOwnerRead.ff q 1) mod 2^32.
Definition live st q:=negb (flag st 236994 && negb (Z.land (deps st q) (word st 165934)=?0)).
Definition port st q (e:ExLoadReplay.origin):=word st (id (ExLoadResponse.entry (fst(fst e))))=ExLoadArray.item st q /\
 ExLoadQueue.address st (snd e)=q.
Lemma channel init env s k n b:
 DutTrace.legal init env s k -> let st:=fst(s k) in ExLoadLast.issued st n b ->
 exists c e, In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
 flag st (id(ld c))=true /\ port st (slot st b) e.
Proof.
 intros L st [_ [p [V W]]].
 destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
 destruct (pick_branch x p b N W) as [z [B K]].
 destruct K as [A [D [U [i [f [rr [t E]]]]]]].
 cbn [fst snd] in U,E. rewrite W in U.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
 pose proof (zip st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) (ExLoadObserver.on_trace _ _ _ _ L)) as Z.
 destruct (proj1 (Forall_forall _ _) Z z B) as [_ (Range&Packet&_)].
 pose proof (proj1 (Forall_forall _ _) (mapped st) _ B) as X.
 destruct z as [[c e] z]. exists c,e. split;[exact (in_combine_l _ _ _ _ B)|]. split;[exact Y|].
 unfold slot. rewrite U. change (port st (ExLoadResolve.index st (ExLoadObserver.history z)) e).
 cbn [fst snd] in X. rewrite X. exact (conj Packet eq_refl).
Qed.
Lemma result init env s k n a q c e:
 DutTrace.legal init env s k -> let st:=fst(s k) in
 0<=q<64 -> In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 flag st (id(ld c))=true -> port st q e ->
 flag st PhysicalGuard.running=true -> flag st 89879=false ->
 NpcDeepLdIqLsuFault.failed st q=false -> live st q=true ->
 LdOwnerRead.index st q=Z.of_nat n -> CsrPathIqLoadTag.destination st q=a -> a<>0 ->
 StateNextProducer.mem_result st n a (ExLoadQueue.response st (snd e)).
Proof.
 intros L st Q P Y [R _] Run F Cl Live Idx Tag NZ.
 destruct (NpcDeepLdIqLsuClean.connected _ _ P) as [_ [D _]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ExLoadArray.fields _ Q) as Fields. unfold ExLoadArray.layout in Fields. rewrite !andb_true_iff in Fields.
 pose proof (ExLoadArray.field_value st q 68 10 1 1 Q (proj2 Fields) ltac:(lia) ltac:(lia)) as Pf.
 destruct (NpcDeepLdIqLsuFaultBit.latch _ Q) as [G W].
 assert (Loc:located (Stq.pg (NpcDeepLdIqLsuFaultBit.target q)) (Stq.ix (NpcDeepLdIqLsuFaultBit.target q)) (LdOwnerRead.ff q 10) 1)
   by (unfold located;rewrite W;auto).
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Loc)) as Bound.
 change (bitSlice (ExLoadArray.item st q) 68 69=word st (LdOwnerRead.ff q 10) mod 2) in Pf.
 rewrite Z.mod_small in Pf by exact Bound.
 assert (Bl:ExLoadResponse.blocked st (fst(fst e))=false).
 { unfold ExLoadResponse.blocked,ExLoadResponse.masked,ExLoadResponse.part. rewrite D.
   cbn [pick ReadZero.t key offset]. rewrite R. change ((bitSlice (ExLoadArray.item st q) 68 69=?1)=false). rewrite Pf. exact Cl. }
 assert (Num:pick st 7 (ExLoadResponse.number (fst(fst e)))=Z.of_nat n).
 { unfold ExLoadResponse.number,ExLoadResponse.part. rewrite D. cbn [pick ReadZero.t key offset]. rewrite R,<-Idx.
   exact (ExLoadArray.field_value st q 178 14 7 7 Q ltac:(tauto) ltac:(lia) ltac:(lia)). }
 assert (V:pick st 7 (ExLoadResponse.preg (fst(fst e)))=a).
 { unfold ExLoadResponse.preg,ExLoadResponse.part. rewrite D. cbn [pick ReadZero.t key offset]. rewrite R,<-Tag.
   exact (ExLoadArray.field_value st q 138 2 7 7 Q ltac:(tauto) ltac:(lia) ltac:(lia)). }
 assert (M:pick st 32 (ExLoadResponse.depends (fst(fst e)))=deps st q).
 { unfold ExLoadResponse.depends,ExLoadResponse.part. rewrite D. cbn [pick ReadZero.t key offset]. rewrite R.
   exact (ExLoadArray.field_value st q 145 1 32 32 Q ltac:(tauto) ltac:(lia) ltac:(lia)). }
 exists c,e,(fst(fst e)). split;[exact P|]. split.
 - unfold ExLoadReplay.hit,ExLoadPackets.chosen,ExLoadPackets.route,ExLoadMux.active,ExLoadResponse.target_tag.
   rewrite Y,Run,F,Bl,V,M,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) NZ). cbn [andb negb orb]. rewrite andb_true_r. exact Live.
 - unfold ExLoadPackets.route,ExLoadFinal.response. rewrite Y,Num,Nat2Z.id. auto.
Qed.
End PipelineLoadChannel.
