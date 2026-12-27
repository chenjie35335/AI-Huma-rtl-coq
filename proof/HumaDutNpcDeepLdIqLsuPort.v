From Huma Require Import HumaDutNpcDeepLdIqLsuConsistent.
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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutStateNextProducer HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPriority HumaDutRobDonePhysical HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutNpcDeepLdIqVersion HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutStqDataVersion HumaDutWbRobNonzero.
From Huma Require Import HumaDutNpcDeepLdIqLsuVersion HumaDutNpcDeepLdIqLsuPins HumaDutNpcDeepLdIqLsuWake HumaDutNpcDeepLdIqLsuGate
 HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuClean HumaDutStqFastTypeQBWakeBroadcast HumaDutReadZero HumaDutExLoadQueue HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadObserver
 HumaDutExLoadResponse HumaDutExLoadPackets HumaDutExLoadMux HumaDutExLoadReplay HumaDutLdOwnerRead HumaDutNpcDeepLdAg
 HumaDutNpcDeepLdIqMemory HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdWindow
 HumaDutSqNextSignals HumaDutStqWrite HumaDutBus.
Module NpcDeepLdIqLsuPort.
Import WbRobRetained StqDataVersion NpcDeepLdIqLsuPriority NpcDeepLdIqLsuPins ExLoadMux
 StqFastTypeQBWakeBroadcast ReadZero Bus.
Definition bank_id i:=245599+Z.of_nat i.
Definition allowed st i:=flag st (hold i)=false \/ supported st (word st (bank_id i))=true.
Definition locate h := if h=?282591 then 245613 else if h=?282564 then 245614 else if h=?282537 then 245615 else 245616.
Definition link (p:channel*ExLoadReplay.origin) := id (ExLoadQueue.first (snd (snd p)))=locate (id (NpcDeepLdIqLsuGate.defer (fst p))).
Lemma routes : Forall link (List.combine ExLoadPaths.channels ExLoadFinal.sources).
Proof. do 4 (apply Forall_cons;[reflexivity|]);constructor. Qed.
Lemma pin i c e : (14<=i<18)%nat -> In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 id (NpcDeepLdIqLsuGate.defer c)=hold i -> id (ExLoadQueue.first (snd e))=bank_id i.
Proof.
 intros I F U. pose proof (proj1 (Forall_forall _ _) routes _ F) as G.
 change (id (ExLoadQueue.first (snd e))=locate (id (NpcDeepLdIqLsuGate.defer c))) in G.
 rewrite G,U. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma sent init env s j c e :
 DutTrace.legal init env s j -> In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 let st:=fst(s j) in flag st (id (ld c))=true ->
 let q:=ExLoadQueue.address st (snd e) in 0<=q<64 /\ NpcDeepLdAg.sent st q=true /\
 LdOwnerRead.index st q=pick st 7 (ExLoadResponse.number (fst(fst e))).
Proof.
 intros L M st E q.
 destruct (NpcDeepLdIqLsuClean.connected _ _ M) as [[r [I [G T]]] [Load _]].
 assert (Meta:exists x, ExLoadObserver.metadata st e x).
 { pose proof (in_combine_r _ _ _ _ M) as D. clear -D L st. revert D.
   pose proof (ExLoadObserver.on_trace _ _ _ _ L) as Z. fold st in Z. induction Z;[contradiction|].
   intros [V|V];[subst;exists y;assumption|now apply IHZ]. }
 destruct Meta as (x&B&D&_). fold q in B,D.
 split;[exact B|]. split.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   refine (NpcDeepLdIqMemory.sent _ _ _ _ H I _ ltac:(unfold StqWrite.flag_of;rewrite <-G;exact E)).
   exists e. split;[exact (in_combine_r _ _ _ _ M)|auto].
 - symmetry. unfold LdOwnerRead.linked in T.
   unfold ExLoadResponse.number,ExLoadResponse.part. rewrite Load.
   pose proof (proj1 (LdOwnerRead.decoded _ _ r B ltac:(rewrite T;exact D))) as H0.
   unfold SqNextSignals.rob_tag,StqWrite.grab in H0. rewrite T in H0. exact H0.
Qed.

Section Value.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i t m p:nat) (r:Z).
Hypotheses (L:DutTrace.legal init env s (S j))
 (E:Priority.event (env j) (env(S j)) (fst(s j)) i)
 (I:(i<8)%nat) (N:StqFastTypeQPlain.no_atomic s (S j))
 (D:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m)
 (R:0<r<32) (T:(S t<=p<j)%nat).
Let v:=version (fst(s j)) j i r.
Theorem wake k u :
 (p<k)%nat -> (14<=u<18)%nat -> snd v<>0 ->
 let st:=fst(s p) in let x:=lane u in
 flag st (id (StqFastTypeQBWakeBroadcast.live x))=true ->
 pick st 7 (tag x)=snd v -> allowed st u ->
 NpcDeepLdIqLsuStable.stable s (S t) k (snd v) (fst v).
Proof.
 intros B U NZ st x A V OK.
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as K.
 pose proof (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E I N D p ltac:(lia)) as Power.
 destruct OK as [O|O];[exact (NpcDeepLdIqLsuStable.wake _ _ _ (S t) k (snd v) (fst v) p u K Power ltac:(lia) U NZ A V O)|].
 destruct (elements u U) as (w&c&e&Pair&W).
 pose proof (NpcDeepLdIqLsuWake.hit _ _ _ p (snd v) _ _ _ _ K Power NZ Pair W A V) as Hit.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 destruct (NpcDeepLdIqLsuWake.enabled _ _ _ _ _ _ H W A) as (Live&Grant&_).
 pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ Hit))) as F.
 unfold ExLoadPackets.chosen,ExLoadPackets.route in F. rewrite Grant in F.
 unfold ExLoadResponse.target_tag in F.
 destruct (ExLoadResponse.blocked _ _) eqn:Blk;[congruence|].
 set (num:=pick st 7 (ExLoadResponse.number (fst(fst e)))).
 set (n:=Z.to_nat num). set (z:=ExLoadFinal.response st c e).
 assert (M:StateNextProducer.mem_result st n (snd v) z).
 { exists c,e,(fst(fst e)). split;[exact Pair|]. split;[exact Hit|].
   unfold ExLoadPackets.route. fold st in Grant. rewrite Grant.
   exact (conj eq_refl (conj Blk (conj F (conj eq_refl eq_refl)))). }
 apply (NpcDeepLdIqLsuVersion.stable init env s j i t m p n r z L E I N D R T NZ M k B).
 intros q Q Sq X _.
 destruct (sent _ _ _ _ _ _ K Pair Grant) as [Z [SE Idx]].
 assert (J:num=Z.of_nat n).
 { unfold n,num. rewrite Z2Nat.id;[reflexivity|]. unfold ExLoadResponse.number,ExLoadResponse.part,pick.
   destruct (ExLoadResponse.is_load _);apply bitSlice_bounds. }
 fold st in Z,SE,Idx. fold num in Idx. rewrite J in Idx.
 assert (Np:StqFastTypeQPlain.no_atomic s p) by (intros h b R0;apply N;lia).
 destruct (NpcDeepTagUnited.maintained _ _ _ _ K Np (FrontRetired.pending _ _ _ _ K Np)) as [Dr [_ Fs]].
 assert (Act:forall b,0<=b<64 -> NpcDeepLdWindow.active s p b).
 { intros b Qb. exact (NpcDeepLdIssue.maintained _ _ _ _ _ K Qb Dr Fs (CsrPathIqLoadPending.closes _ _ _ _ K Np)). }
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ p q _ n (prefix _ _ _ _ (S p) L ltac:(lia)) ltac:(lia) Q
     (Act _ Q) (proj1 (andb_prop _ _ Sq)) X Z (Act _ Z) (proj1 (andb_prop _ _ SE)) Idx) as Eq.
 rewrite Eq. unfold ExLoadQueue.address. fold st in Live. rewrite Live,(pin _ _ _ U Pair (proj1 W)). exact (NpcDeepLdIqLsuConsistent.singleton _ _ O).
Qed.
End Value.
End NpcDeepLdIqLsuPort.
