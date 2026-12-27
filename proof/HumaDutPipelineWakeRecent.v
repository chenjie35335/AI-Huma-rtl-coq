From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutArb.
Import Arb.

From Huma Require Import HumaDutArbIssue HumaDutArbProducer.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqFastTypeQBWakeMux HumaDutStqFastTypeQBWakeBroadcast
 HumaDutArbResults.

From Huma Require Import HumaDutWbRobRetained HumaDutWbRobCommit HumaDutWbRobEdge
 HumaDutStateNextLocal HumaDutStateNextVisible HumaDutStateNextProducer
 HumaDutStqFastTypeQBHeldBefore HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQBHeldSeedOwner
 HumaDutCsrPathIqLoadMatch HumaDutStqFastTypeQBWakeStart HumaDutNpcDeepLdIqLsuOwner
 HumaDutNpcDeepLdIqLsuGate HumaDutCsrPathIqPairUnique HumaDutRetire HumaDutReadZero
 HumaDutExLoadPaths HumaDutExLoadFinal HumaDutExLoadReplay HumaDutExLoadPackets
 HumaDutExLoadResponse.
From Huma Require Import HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource.
Module PipelineWakeRecent.
Import WbRobRetained StqFastTypeQBWakeBroadcast StqFastTypeQBWakeStart.
Lemma prior init env s p i v :
 DutTrace.legal init env s (S p) -> DutTrace.signal (env (S p)) reset_n_id 1 1 ->
 (i<4)%nat -> v<>0 -> pick (fst(s(S p))) 7 (tag (lane i))=v ->
 (0<p)%nat /\ MatchDecodeBus.powered (env p)=true /\
 exists m z, StateNextProducer.issued (fst(s p)) m v z.
Proof.
 intros L R I V E.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. destruct (Frame.at_edge _ _ _ _ P) as [f J].
 pose proof (WbRobCommit.running _ _ _ _ L R) as U.
 assert (A:ArbResults.results (fst(s p)) v<>[]).
 { intro X.
   pose proof (proj2 (ArbProducer.silent _ _) (proj2 (ArbResults.quiet _ _ _ J) X)) as Y.
   pose proof (ArbIssue.on_trace _ _ _ _ _ L V) as D.
   unfold Arb.write in D. cbv zeta in D. rewrite U,Y,(StqFastTypeQBWakeMux.written _ _ H _ _ I V E) in D.
   discriminate. }
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ P (StateNextVisible.active _ _ _ _ A)) as D.
 split.
 - destruct p;[|lia]. destruct L as (a1&a2&a3&a4&_&_&_&_&_&Z&_).
   discriminate (Retire.unique _ _ _ _ _ (NpcDeepLifeWait.power _ _ _ _ P D) Z).
 - split;[exact D|].
   destruct (ArbResults.results (fst(s p)) v) as [|z zs] eqn:B;[congruence|].
   destruct (StateNextProducer.origin _ _ _ _ v z P V ltac:(rewrite B;left;reflexivity)) as [m M].
   exists m,z. exact M.
Qed.

Definition delayed (s:nat->IFF) p n v :=
 let st:=fst(s(Nat.pred p)) in
 (1<p)%nat /\ owner s p v n /\ owner s (Nat.pred p) v n /\
 exists c e b,
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\
 ExLoadReplay.hit st v c e=true /\ ExLoadPackets.route st c (fst e)=Some b /\
 Z.to_nat (pick st 7 (ExLoadResponse.number b))=n /\
 flag st (ReadZero.id (NpcDeepLdIqLsuGate.defer c))=true.
Theorem source init env s t p i v n :
 DutTrace.legal init env s t -> StqFastTypeQPlain.no_atomic s t ->
 (0<p /\ S p<t)%nat -> DutTrace.signal (env (S p)) reset_n_id 1 1 ->
 (i<4)%nat -> pick (fst(s p)) 7 (tag (lane i))=v ->
 owner s (S p) v n -> delayed s p n v.
Proof.
 intros L N P U I E G. destruct p as [|p];[lia|].
 pose proof G as [[B T] _].
 assert (NZ:v<>0) by (rewrite <- T;exact (proj2 B)).
 pose proof (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S(S p)) L ltac:(lia)) B) as R.
 pose proof (prefix _ _ _ _ (S p) L ltac:(lia)) as K.
 destruct (prior _ _ _ _ _ _ K R I NZ E) as (J&D&m&z&M).
 destruct (StqFastTypeQBHeldOnceEdge.owner _ _ _ _ (CsrPathIqLoadMatch.issue _ _ _ _ p L N ltac:(lia)) NZ M) as [A Y].
 destruct (CsrPathIqPairUnique.pair init env s t p (S(S p)) m n L N ltac:(lia)
   D (StqFastTypeQBHeldSeedOwner.rst _ _ U)
   (CsrPathIqPairSource.active _ _ _ _ A) (CsrPathIqPairSource.active _ _ _ _ B)
   (eq_trans Y (eq_sym T))) as [-> W].
 destruct t as [|t];[lia|].
 pose proof (earlier init env s t (S p) v n L N ltac:(lia) G (W (S p) ltac:(lia))) as O.
 split;[lia|]. split;[exact O|]. split;[exact (earlier init env s t p v n L N ltac:(lia) O (W p ltac:(lia)))|].
 destruct M as [M|(c&e&b&Q&H&F&_&_&Eq&_)].
 - pose proof (StqFastTypeQBHeldOnceEdge.cleared _ _ _ _ _ _ _ K M (W p ltac:(lia))) as Z.
   unfold WbRobEdge.ready in Z. destruct O as [_ C]. congruence.
 - exists c,e,b. exact (conj Q (conj H (conj F (conj Eq
    (NpcDeepLdIqLsuOwner.deferred _ _ _ _ p v n c e L N ltac:(lia) R O Q H))))).
Qed.
End PipelineWakeRecent.
