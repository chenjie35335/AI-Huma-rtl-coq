From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqMemory HumaDutExLoadArray
 HumaDutStateNextProducer HumaDutBus.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutExLoadPackets HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerRead HumaDutStqWrite HumaDutReadZero
 HumaDutStq.
From Huma Require Import HumaDutGuard HumaDutNpcDeepLdIqLsuFault HumaDutExLoadObserver
 HumaDutExLoadQueue HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqNoSc HumaDutStateNextRetiredTag
 HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQPlain HumaDutWbRobRetained
 HumaDutNpcDeepLdDistinct HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue
 HumaDutNpcDeepTagUnited HumaDutFrontRetired.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutExLoadQueue HumaDutNpcDeepLdKeep HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLdMask.
From Huma Require Import HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutNpcDeepLdPickMask HumaDutNpcDeepLdPickPrefix.
From Huma Require Import HumaDutNpcDeepLdPickRequest.
From Huma Require Import HumaDutNpcDeepLdPickRoute.
From Huma Require Import HumaDutNpcDeepLdBound HumaDutNpcDeepLdEval HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdResponse.


From Huma Require Import HumaDutPipelineLoadConsensus HumaDutPipelineLoadEqual HumaDutPipelineLoadPending
 HumaDutPipelineLoadUnique HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqLsuTlCheck
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect HumaDutEdge.
Module PipelineLoadTwin.
Import Bus ReadZero ExLoadMux NpcDeepLdWindow WbRobRetained NpcDeepLdIqLsuClean
 NpcDeepLdMask NpcDeepLdBound NpcDeepLdPickRoute NpcDeepLdEval NpcBankCheck ExLoadQueue.
Lemma enabled d st r : observed d st -> In r ExLoadQueue.lanes -> flag st (id (live_in r))=true ->
 exists c e, In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
 snd e=r /\ flag st (id (ld c))=true.
Proof.
 intros H R A.
 assert (W:exists v c e,In v NpcDeepLdMask.ports /\ In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\ data v=r /\ fire v=ld c /\ snd e=r).
 { destruct R as [<-|[<-|[<-|[<-|[]]]]].
   - exists c0. eexists _,_. split;[left;reflexivity|]. split;[left;reflexivity|]. repeat split.
   - exists c1. eexists _,_. split;[right;left;reflexivity|]. split;[right;left;reflexivity|]. repeat split.
   - exists c2. eexists _,_. split;[right;right;left;reflexivity|]. split;[right;right;left;reflexivity|]. repeat split.
   - exists c3. eexists _,_. split;[right;right;right;left;reflexivity|]. split;[right;right;right;left;reflexivity|]. repeat split.
 }
 destruct W as (v&c&e&I&Pair&<-&D0&E0).
 exists c,e. refine (conj Pair (conj E0 _)). rewrite <-D0.
 destruct (outputs _ I) as (x&xs&U&X&W).
 pose proof (proj1 (Forall_forall _ _) NpcDeepLdPickRoute.cert _ W) as Y.
 pose proof (proj1 (Forall_forall _ _) NpcDeepLdMask.all _ I) as (_&V&_).
 destruct Y as (_&_&_&Z0&_).
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U
    (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ Z0)))),A. reflexivity.
Qed.
Definition load_packet st n a q :=
 exists c e, In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
 flag st (id (ld c))=true /\
 word st (id (ExLoadResponse.entry (fst (fst e))))=ExLoadArray.item st q /\
 ExLoadReplay.hit st a c e=true /\ ExLoadResponse.blocked st (fst(fst e))=false /\
 pick st 7 (ExLoadResponse.preg (fst(fst e)))=a /\
 Z.to_nat (pick st 7 (ExLoadResponse.number (fst(fst e))))=n.
Import SqNextSensors.
Lemma observed_packet init env s j n a z :
 DutTrace.legal init env s j -> StateNextProducer.mem_result (fst(s j)) n a z ->
 (exists q,0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\ LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\
  load_packet (fst(s j)) n a q) \/ NpcDeepPartSource.read_sc (fst(s j)) n.
Proof.
 intros L (c&e&p&M&Hit&Y&F&U&X&R).
 destruct (NpcDeepLdIqLsuClean.connected _ _ M) as [[r [I [G T]]] [Load Q]].
 assert (W:pick (fst(s j)) 7 (ExLoadResponse.number p)=Z.of_nat n).
 { rewrite <-X,Z2Nat.id;[reflexivity|].
   unfold pick. destruct (Bus.offset _) as [o|] eqn:Off.
   - exact (proj1 (bitSlice_bounds o (o+7) _)).
   - unfold ExLoadResponse.number,ExLoadResponse.part in Off. destruct (ExLoadResponse.is_load p);discriminate. }
 unfold ExLoadPackets.route in Y.
 destruct (flag (fst(s j)) (id (ld c))) eqn:E.

 - inversion Y;subst p. left.
   assert (Meta:exists x, ExLoadObserver.metadata (fst(s j)) e x).
   { pose proof (in_combine_r _ _ _ _ M) as D. clear -D L. revert D.
     pose proof (ExLoadObserver.on_trace _ _ _ _ L) as Z. induction Z;[contradiction|].
     intros [V|V];[subst;exists y;assumption|now apply IHZ]. }
   set (q:=ExLoadQueue.address (fst(s j)) (snd e)).
   destruct Meta as (x&B&D&_). fold q in B,D.
   exists q. split;[exact B|]. split.
   + destruct (Frame.at_edge _ _ _ _ L) as [d H].
     refine (NpcDeepLdIqMemory.sent _ _ _ _ H I _ ltac:(unfold StqWrite.flag_of;rewrite <-G;exact E)).
     exists e. split;[exact (in_combine_r _ _ _ _ M)|auto].
   + split.
     * rewrite <-W. symmetry. unfold LdOwnerRead.linked in T.
       unfold ExLoadResponse.number,ExLoadResponse.part. rewrite Load.
       pose proof (proj1 (LdOwnerRead.decoded _ _ r B ltac:(rewrite T;exact D))) as H0.
       unfold SqNextSignals.rob_tag,StqWrite.grab in H0. rewrite T in H0. exact H0.
     * exists c,e. exact (conj M (conj E (conj D (conj Hit (conj F (conj U X)))))).
 - destruct (flag (fst(s j)) (id (sc c))) eqn:F0;[|discriminate].
   inversion Y;subst p. right. exists c. split;[exact (in_combine_l _ _ _ _ M)|].
   split;[exact E|]. split;[exact F0|]. rewrite Q. exact W.
Qed.

Theorem recover_packet init env s h j n a z q:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (j<h)%nat ->
 StateNextProducer.mem_result (fst(s j)) n a z -> 0<=q<64 ->
 present s q j=true -> LdOwnerRead.index (fst(s j)) q=Z.of_nat n ->
 load_packet (fst(s j)) n a q.
Proof.
 intros L N J M Q B D.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as K.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N J M)) as P.
 assert (Nk:StqFastTypeQPlain.no_atomic s j) by (intros t i Y;apply N;lia).
 destruct (observed_packet _ _ _ _ _ _ _ K M) as [(b&X&Y&E&Z)|S0].
 - destruct (NpcDeepTagUnited.maintained _ _ _ _ K Nk (FrontRetired.pending _ _ _ _ K Nk)) as [Dr [_ F]].
   assert (A:forall r,0<=r<64 -> NpcDeepLdWindow.active s j r).
   { intros r W. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K W Dr F (CsrPathIqLoadPending.closes _ _ _ _ K Nk)). }
   pose proof (NpcDeepLdDistinct.exclusive _ _ _ j q b n (prefix _ _ _ _ (S j) L ltac:(lia)) P Q
     (A _ Q) B D X (A _ X) (proj1 (andb_prop _ _ Y)) E) as Eq. subst b. exact Z.
 - destruct M as (c&e&p&_&Y&_). unfold ExLoadReplay.hit in Y.
   assert (R:flag (fst(s j)) PhysicalGuard.running=true)
    by (destruct (flag _ _) eqn:R;[reflexivity|discriminate]).
   exfalso. exact (NpcDeepLdIqNoSc.excluded _ _ _ _ _ K Nk P
    (StateNextRetiredTag.run _ _ _ _ K (StqFastTypeQBHeldBefore.power _ _ _ _ K R)) S0).
Qed.
Lemma replicate init env s j n a q r:
 DutTrace.legal init env s j -> let st:=fst(s j) in load_packet st n a q ->
 In r (NpcDeepLdIqLsuPriority.inputs st q) -> take st r=true ->
 StateNextProducer.mem_result st n a (PipelineLoadEqual.payload st r).
Proof.
 intros L st (c&e&M&Y&D&Hit&Bl&Tag&Idx) R Take.
 apply filter_In in R as [I A]. unfold NpcDeepLdIqLsuPriority.matches in A.
 rewrite andb_true_iff,Z.eqb_eq in A. destruct A as [F Q].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (enabled _ _ _ H I F) as (b&u&Pair&<-&Fire).
 fold st in Fire.
 assert (Meta:exists x,ExLoadObserver.metadata st u x).
 { pose proof (in_combine_r _ _ _ _ Pair) as B. clear -B L st. revert B.
   pose proof (ExLoadObserver.on_trace _ _ _ _ L) as Z. fold st in Z. induction Z;[contradiction|].
   intros [V|V];[subst;exists y;assumption|now apply IHZ]. }
 destruct Meta as (x&_&Data&_). unfold address in Data. rewrite F,Q,<-D in Data.
 destruct (NpcDeepLdIqLsuClean.connected _ _ M) as [_ [Load _]]. destruct (NpcDeepLdIqLsuClean.connected _ _ Pair) as [_ [Load2 _]].
 exists b,u,(fst(fst u)). refine (conj Pair (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
 - unfold ExLoadReplay.hit,ExLoadPackets.chosen,ExLoadPackets.route,ExLoadMux.active in Hit |- *.
   rewrite Y in Hit. rewrite Fire.
   unfold ExLoadResponse.target_tag,ExLoadResponse.blocked,ExLoadResponse.masked,
    ExLoadResponse.preg,ExLoadResponse.depends,ExLoadResponse.part in Hit |- *.
   rewrite Load in Hit. rewrite Load2. cbn [pick ReadZero.t key offset] in Hit |- *. rewrite Data. exact Hit.
 - unfold ExLoadPackets.route. now rewrite Fire.
 - unfold ExLoadResponse.blocked,ExLoadResponse.masked,ExLoadResponse.part in Bl |- *.
   rewrite Load in Bl. rewrite Load2. cbn [pick ReadZero.t key offset] in Bl |- *. rewrite Data. exact Bl.
 - unfold ExLoadResponse.preg,ExLoadResponse.part in Tag |- *.
   rewrite Load in Tag. rewrite Load2. cbn [pick ReadZero.t key offset] in Tag |- *. rewrite Data. exact Tag.
 - unfold ExLoadResponse.number,ExLoadResponse.part in Idx |- *.
   rewrite Load in Idx. rewrite Load2. cbn [pick ReadZero.t key offset] in Idx |- *. rewrite Data. exact Idx.
 - unfold ExLoadFinal.response,ExLoadQueue.response. rewrite Fire,Take. reflexivity.
Qed.
Definition twin st n a:=exists x y,x<>y /\ StateNextProducer.mem_result st n a x /\ StateNextProducer.mem_result st n a y.
Theorem both init env s h p n a z q:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat ->
 StateNextProducer.mem_result (fst(s p)) n a z -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s p)) q=true -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n ->
 NpcDeepLdKeep.state (fst(s p)) q=9 -> PipelineLoadEqual.different (fst(s p)) q ->
 twin (fst(s p)) n a.
Proof.
 intros L N T M Q S0 X B (r&u&R&U&Diff).
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N T M)) as P.
 pose proof (proj1 (NpcDeepLdIqLsuClean.recover _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ S0)) X)) as F.
 pose proof (recover_packet _ _ _ _ _ _ _ _ _ L N T M Q (proj1 (andb_prop _ _ S0)) X) as Packet.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 destruct (NpcDeepLdIqLsuBack.before _ _ _ _ _ K ltac:(intros v b H;apply N;lia) P Q S0 B F) as [j [-> Y]].
 assert (Out:forall l,In l (NpcDeepLdIqLsuPriority.inputs (fst(s(S(S j)))) q) ->
   StateNextProducer.mem_result (fst(s(S(S j)))) n a (PipelineLoadEqual.payload (fst(s(S(S j)))) l)).
 { intros l W. apply (replicate _ _ _ _ _ _ _ _ K Packet W).
   apply filter_In in W as [I D].
   pose proof (PipelineLoadPending.prior _ _ _ _ L j q ltac:(lia) Q S0 B) as J.
   exact (NpcDeepLdIqLsuTlCheck.clean _ _ _ _ _ _ K Q I D Y
     (PipelineLoadUnique.unique _ _ _ _ _ (DutEdge.previous _ _ _ _ K)
      (PipelineLoadPending.exclusive _ _ _ _ L N j q ltac:(lia)))). }
 eexists _,_. exact (conj Diff (conj (Out _ R) (Out _ U))).
Qed.
End PipelineLoadTwin.
