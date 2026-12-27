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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutExLoadAgCheck HumaDutStq.
From Huma Require Import HumaDutStateNextPush HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPushGate HumaDutStateNextPriority HumaDutStateNextCondition
 HumaDutStateNextStep LatestVisibleWrite HumaDutStateNextPoolHistory.
From Huma Require Import HumaDutStateNextPushEnable HumaDutRobDoneBase HumaDutRobDoneTally
 HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStateNextPushIndex.
From Huma Require Import HumaDutReadZero HumaDutStateNextMap HumaDutDest.
From Huma Require Import HumaDutStateNextPushTree HumaDutStateNextPushEnable.
From Huma Require Import HumaDutStateNextPushSelect HumaDutStateNextMerge HumaDutWbBase.
From Huma Require Import HumaDutStateNextPushPayload HumaDutStateNextPushSpan HumaDutStateNextPushRank
 HumaDutStateNextPoolStep.
From Huma Require Import HumaDutReclaim HumaDutCsrIrq HumaDutRobFlags HumaDutDestTrace HumaDutPriority
 HumaDutRobDonePhysical HumaDutRobDoneIndex HumaDutRobDoneCapacity HumaDutStateNextPushEvent HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextRelease HumaDutStateNextClaim HumaDutMatchDecodeBus
 HumaDutStateNextWriters HumaDutStateNextFree HumaDutStateNextWindow HumaDutStateNextInput.
Module StateNextRetiredTag.
Import Bus LoadLogic StateNextPoolHistory StateNextPushPayload StateNextPushEvent WbRobRetained.
Definition physical env (s:nat->IFF) k a v i :=
 let st:=fst (s k) in let n:=RobPhysical.index st i in
 Priority.event (env k) (env (S k)) st i /\
 action st i a v /\ (n<128)%nat /\
 RobFlags.exceptions st i=false /\ CsrIrq.taken st=false /\
 word st (StateNextRelease.balance i)=0 /\
 RobIndex.phy_pending st n=0 /\ bitSlice (RobPhysical.entry st n) 88 95=v.
Lemma run start env s k:DutTrace.legal start env s k ->
 ExDivTrace.rst env k=true -> DutTrace.signal (env k) reset_n_id 1 1.
Proof.
 intros L R. destruct (RobCapacity.reset_value _ _ _ _ L) as [[] X];[exact X|].
 unfold ExDivTrace.rst,flag,word in R. rewrite (proj2 X) in R. discriminate.
Qed.
Lemma retired start env s p a v k :
 DutTrace.legal start env s p -> ExDivTrace.rst env p=true -> 0<=a<128 ->
 last env s a v p k -> write_back env s a v k ->
 exists i,physical env s k a v i.
Proof.
 intros L R A [K [_ H]] X. pose proof (prefix _ _ _ _ k L ltac:(lia)) as T.
 destruct (proj1 (write_iff _ _ _ _ _ _ T A) X) as [B [i G]].
 assert (Q:ExDivTrace.rst env (S k)=true).
 { destruct (Nat.eq_dec (S k) p) as [->|N];[exact R|exact (proj1 (H (S k) ltac:(lia)))]. }
 pose proof (prefix _ _ _ _ (S k) L ltac:(lia)) as Y.
 destruct (Frame.at_edge _ _ _ _ T) as [d O].
 pose proof G as [I [F [_ Z]]].
 destruct (StateNextRelease.retirement _ _ _ O I F) as (V & _ & E & Irq & C).
 assert (D:Priority.event (env k) (env (S k)) (fst (s k)) i)
   by exact (conj (run _ _ _ _ Y Q) (conj (run _ _ _ _ T B) V)).
 destruct (RobPhysical.event _ _ _ _ _ Y D) as (_ & _ & _ & M).
 destruct (M i (Nat.le_refl _)) as [N [W P]].
 exists i. split;[exact D|]. split;[exact G|]. split;[exact N|]. split;[exact E|].
 split;[exact Irq|]. split;[exact C|]. split;[exact (P Irq)|].
 rewrite <-W. exact Z.
Qed.
Theorem collision start env s p q a b v :
 DutTrace.legal start env s p -> DutTrace.legal start env s q ->
 ExDivTrace.rst env p=true -> ExDivTrace.rst env q=true ->
 0<=a<128 -> 0<=b<128 -> pair env s a b v p q ->
 (exists k i,last env s a v p k /\ physical env s k a v i) \/
 (exists k i,last env s b v q k /\ physical env s k b v i).
Proof.
 intros L M P Q A B (k & l & X & Y & [Z|Z]).
 - left. destruct (retired _ _ _ _ _ _ _ L P A X Z) as [i I]. exists k,i. auto.
 - right. destruct (retired _ _ _ _ _ _ _ M Q B Y Z) as [i I]. exists l,i. auto.
Qed.
Import StateNextClaim StateNextWindow.
Definition released_from env s p addr v :=
 exists k i,last env s addr v p k /\ physical env s k addr v i.
Definition origin env s p addr v :=
 (exists k,last env s addr v p k /\ seed env addr v k) \/ released_from env s p addr v.
Lemma release_or_reset start env s p a v k :
 DutTrace.legal start env s p -> ExDivTrace.rst env p=true -> 0<=a<128 ->
 last env s a v p k -> origin env s p a v.
Proof.
 intros L P A X. destruct (proj1 (proj2 X)) as [B|B].
 - left. exists k. now split.
 - right. destruct (retired _ _ _ _ _ _ _ L P A X B) as [i D]. exists k,i. now split.
Qed.
Theorem classify start env s k m n n' v t i p u h q :
 DutTrace.legal start env s k -> (m<=k)%nat -> v<>0 ->
 ((m<S (S t))%nat \/ n<>n') ->
 trace env s k n v t i p -> trace env s m n' v u h q ->
 let x:=fst (s p) in let y:=fst (s q) in
 (p=q -> i<>h) /\
 (StateNextReuse.bypassed x v i \/ StateNextReuse.bypassed y v h \/
  exists r l, StateNextFree.grant x i v r /\ StateNextFree.grant y h v l /\
  let a:=address x r in let b:=address y l in
   ((a=b /\ p<>q /\ origin env s p a v /\ origin env s q b v) \/
   (a<>b /\ (released_from env s p a v \/ released_from env s q b v)))).
Proof.
 intros L M V D X Y x y.
 destruct (StateNextWriters.classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ L M V D X Y) as [N C].
 split;[exact N|]. destruct C as [C|[C|(r & l & F & G & Z)]];[now left|now right;left|].
 right;right. exists r,l. split;[exact F|]. split;[exact G|].
 destruct X as [T [_ [_ [[P [R _]] _]]]]. destruct Y as [U [_ [_ [[Q [S0 _]] _]]]].
 pose proof (prefix _ _ _ _ p L ltac:(lia)) as LP.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as LQ.
 assert (A:0<=address x r<128) by (apply Z.mod_pos_bound;lia).
 assert (B:0<=address y l<128) by (apply Z.mod_pos_bound;lia).
 destruct Z as [(E & Diff & w & z & W & Z)|[E F0]].
 - left. exact (conj E (conj Diff (conj (release_or_reset _ _ _ _ _ _ _ LP R A W)
      (release_or_reset _ _ _ _ _ _ _ LQ S0 B Z)))).
 - right. split;[exact E|exact (collision _ _ _ _ _ _ _ _ LP LQ R S0 A B F0)].
Qed.
End StateNextRetiredTag.
