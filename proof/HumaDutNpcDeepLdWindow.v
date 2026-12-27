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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdState HumaDutRobDoneRecovery.
Module NpcDeepLdWindow.
Import NpcDeepLdState LdOwnerUpdate LdOwnerHistory WbRobRetained.
Definition retains st after q :=
 busy after q=true -> allocated st q=false -> busy st q=true.
Definition clears st after q :=
 busy after q=true -> flag st 89879=false.
Definition owned st after q :=
 busy after q=true -> allocated st q=false ->
 NpcDeepLifeWindow.holds st (Z.to_nat (LdOwnerRead.index st q)).
Definition active (s:nat->IFF) j q:=
 forall t,(0<t<j)%nat -> let st:=fst(s t) in let after:=fst(s(S t)) in
 retains st after q /\ clears st after q /\ owned st after q.
Definition present (s:nat->IFF) q t := busy (fst(s t)) q.
Definition pushed (s:nat->IFF) q t := allocated (fst(s t)) q.
Definition run (s:nat->IFF) q t := present s q (S t).
Definition span s q m k := PipelineOrigin.window (run s q) (pushed s q) m k.
Lemma powered init env s t q : DutTrace.legal init env s (S t) -> 0<=q<64 ->
 present s q (S t)=true -> (0<t)%nat /\ MatchDecodeBus.powered (env t)=true.
Proof.
 intros L Q X. pose proof (proj1 (step _ _ _ _ _ L Q X)) as P.
 split.
 - destruct t;[|lia]. destruct L as (x&i&o&r&_&_&_&_&_&A&_).
   discriminate (Retire.unique _ _ _ _ _ P A).
 - destruct P as [_ P]. change (sfind 2 (env t)=value 1 1) in P.
   unfold MatchDecodeBus.powered,flag,word. rewrite P. reflexivity.
Qed.
Lemma history init env s m q : DutTrace.legal init env s m -> (0<m)%nat -> 0<=q<64 ->
 (forall t,(0<t<m)%nat -> retains (fst(s t)) (fst(s(S t))) q) ->
 present s q m=true -> exists k,span s q m k.
Proof.
 intros L M Q R X. apply (NpcDeepLdOrigin.source (present s q) (pushed s q)).
 - intros p P F Y. pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S p) L ltac:(lia)) Q F)) as N.
   specialize (R p ltac:(lia) F Y). destruct p;[lia|exact R].
 - destruct m;[lia|exact X].
Qed.
Lemma recent s q m k : span s q m k -> latest s m q=Some k.
Proof.
 intros (K&X&Y&A). apply most_recent. split;[exact K|]. split;[exact Y|intros;apply A;lia].
Qed.
Lemma older init env s m q k t : DutTrace.legal init env s m -> 0<=q<64 -> span s q m k ->
 (k<t<=m)%nat -> identity (fst(s t)) q=identity (fst(s m)) q.
Proof.
 intros L Q W T.
 assert (K:latest s t q=Some k).
 { apply most_recent. destruct W as (_&_&Y&A). split;[lia|]. split;[exact Y|intros;apply A;lia]. }
 rewrite (reconstructed _ _ _ _ _ L Q),(reconstructed _ _ _ _ _ (prefix _ _ _ _ t L ltac:(lia)) Q).
 unfold provenance. rewrite K,(recent _ _ _ _ W). reflexivity.
Qed.
Lemma allocation init env s m q k n : DutTrace.legal init env s m -> 0<=q<64 ->
 span s q m k -> LdOwnerRead.index (fst(s m)) q=Z.of_nat n ->
 (n<128)%nat /\ WbRobEdge.replaced (fst(s k)) n=true.
Proof.
 intros L Q W T.
 assert (N:(n<128)%nat) by (unfold LdOwnerRead.index in T;pose proof (Z.mod_pos_bound (word (fst(s m)) (LdOwnerRead.ff q 14)) 128 ltac:(lia));lia).
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (D:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (I:(8*(n/8)+n mod 8=n)%nat) by (symmetry;apply Nat.div_mod;lia).
 rewrite <-I in T at 1.
 pose proof (proj1 (LdOwnerUnique.coallocated _ _ _ _ _ _ _ _ L Q B D (recent _ _ _ _ W) T)) as A.
 rewrite (NpcNextLife.fire _ _ N) in A. exact (conj N A).
Qed.
Theorem generation init env s j q m n :
 DutTrace.legal init env s j -> (0<m<j)%nat -> 0<=q<64 ->
 active s j q -> present s q m=true -> LdOwnerRead.index (fst(s m)) q=Z.of_nat n ->
 exists k, span s q m k /\ RobRecover.live (fst(s m)) n /\ unallocated s (S k) (S m) n.
Proof.
 intros L M Q O B T. pose proof (prefix _ _ _ _ m L ltac:(lia)) as P.
 destruct (history _ _ _ _ _ P ltac:(lia) Q ltac:(intros;apply O;lia) B) as [k W].
 destruct (allocation _ _ _ _ _ _ _ P Q W T) as [N A].
 exists k. split;[exact W|].
 pose proof W as (K&F&Y&C).
 assert (D:forall t,(k<=t<m)%nat -> present s q (S t)=true).
 { intros t J. destruct (Nat.eq_dec t k) as [->|R];[exact F|apply C;lia]. }
 pose proof (proj1 (powered _ _ _ _ _ (prefix _ _ _ _ (S k) L ltac:(lia)) Q F)) as K0.
 apply (NpcDeepLifeWindow.segment _ _ _ _ _ _ (prefix _ _ _ _ (S m) L ltac:(lia)) K N A).
 - intros t J. split.
   + exact (proj2 (powered _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) Q (D t J))).
   + exact (proj1 (proj2 (O t ltac:(lia))) (D t J)).
 - intros t J. pose proof (proj2 (proj2 (O t ltac:(lia))) (D t ltac:(lia)) (proj2 (C t J))) as X.
   pose proof (f_equal (@fst Z Z) (older _ _ _ _ _ _ t P Q W ltac:(lia))) as G.
   change (LdOwnerRead.index (fst(s t)) q=LdOwnerRead.index (fst(s m)) q) in G.
   rewrite G,T,Nat2Z.id in X. exact X.
Qed.
End NpcDeepLdWindow.
