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
Module NpcDeepLdIqLsuClean.
Import Bus ReadZero ExLoadMux SqNextSensors NpcDeepLdWindow WbRobRetained NpcDeepLdIqLsuFault.
Definition together (pair:ExLoadMux.channel*ExLoadReplay.origin):=let ' (c,e):=pair in
 (exists r,In r ports /\ id (ld c)=Stq.id (grant r) /\
 LdOwnerRead.linked r e) /\ ExLoadResponse.is_load (fst (fst e))=true /\
 secondary (rob c)=ExLoadResponse.number (snd (fst e)).
Lemma connected c e: In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) -> together (c,e).
Proof.
 refine (proj1 (Forall_forall together _) _ (c,e)).
 constructor;[split;[|split;reflexivity]; eexists;split;[left;reflexivity|split;reflexivity]|].
 constructor;[split;[|split;reflexivity]; eexists;split;[right;left;reflexivity|split;reflexivity]|].
 constructor;[split;[|split;reflexivity]; eexists;split;[right;right;left;reflexivity|split;reflexivity]|].
 constructor;[split;[|split;reflexivity]; eexists;split;[right;right;right;left;reflexivity|split;reflexivity]|].
 constructor.
Qed.

Definition lane st q z:=exists c e,
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
 flag st (id (ld c))=true /\ q=ExLoadQueue.address st (snd e) /\
 z=ExLoadQueue.response st (snd e).
Lemma actual init env s j n a z :
 DutTrace.legal init env s j -> StateNextProducer.mem_result (fst(s j)) n a z ->
 (exists q,0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\ LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\
  failed (fst(s j)) q=false /\ lane (fst(s j)) q z) \/ NpcDeepPartSource.read_sc (fst(s j)) n.
Proof.
 intros L (c&e&p&M&_&Y&F&U&X&R).
 destruct (connected _ _ M) as [[r [I [G T]]] [Load Q]].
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
     * split.
       -- unfold ExLoadResponse.blocked,ExLoadResponse.masked,ExLoadResponse.part in F. rewrite Load in F.
          change ((bitSlice (word (fst(s j)) (id (ExLoadResponse.entry (fst (fst e))))) 68 69 =?1)=false) in F.
          pose proof (ExLoadArray.fields _ B) as V. unfold ExLoadArray.layout in V. rewrite !andb_true_iff in V.
          rewrite D,(ExLoadArray.field_value _ _ 68 10 1 1 B (proj2 V) ltac:(lia) ltac:(lia)) in F.
          unfold failed,flag,LdOwnerRead.ff. apply Z.eqb_neq. apply Z.eqb_neq in F. intro C. rewrite C in F. contradiction.
       -- exists c,e. split;[exact M|]. split;[exact E|]. split;[reflexivity|].
          unfold ExLoadFinal.response in R. rewrite E in R. symmetry. exact R.
 - destruct (flag (fst(s j)) (id (sc c))) eqn:F0;[|discriminate].
   inversion Y;subst p. right. exists c. split;[exact (in_combine_l _ _ _ _ M)|].
   split;[exact E|]. split;[exact F0|]. rewrite Q. exact W.
Qed.

Theorem recover init env s h j n a z q:
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (j<h)%nat ->
 StateNextProducer.mem_result (fst(s j)) n a z -> 0<=q<64 ->
 present s q j=true -> LdOwnerRead.index (fst(s j)) q=Z.of_nat n ->
 failed (fst(s j)) q=false /\ lane (fst(s j)) q z.
Proof.
 intros L N J M Q B D.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as K.
 pose proof (proj1 (CsrPathIqLoadResult.selected _ _ _ _ _ _ _ _ L N J M)) as P.
 assert (Nk:StqFastTypeQPlain.no_atomic s j) by (intros t i Y;apply N;lia).
 destruct (actual _ _ _ _ _ _ _ K M) as [(b&X&Y&E&Z)|S0].
 - destruct (NpcDeepTagUnited.maintained _ _ _ _ K Nk (FrontRetired.pending _ _ _ _ K Nk)) as [Dr [_ F]].
   assert (A:forall r,0<=r<64 -> active s j r).
   { intros r W. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K W Dr F (CsrPathIqLoadPending.closes _ _ _ _ K Nk)). }
   pose proof (NpcDeepLdDistinct.exclusive _ _ _ j q b n (prefix _ _ _ _ (S j) L ltac:(lia)) P Q
     (A _ Q) B D X (A _ X) (proj1 (andb_prop _ _ Y)) E) as Eq. subst b. exact Z.
 - destruct M as (c&e&p&_&Y&_). unfold ExLoadReplay.hit in Y.
   assert (R:flag (fst(s j)) PhysicalGuard.running=true)
    by (destruct (flag _ _) eqn:R;[reflexivity|discriminate]).
   exfalso. exact (NpcDeepLdIqNoSc.excluded _ _ _ _ _ K Nk P
    (StateNextRetiredTag.run _ _ _ _ K (StqFastTypeQBHeldBefore.power _ _ _ _ K R)) S0).
Qed.
End NpcDeepLdIqLsuClean.
