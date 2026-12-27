From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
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

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory.
From Huma Require Import HumaDutArbResults HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive
 HumaDutStqDataTag.
Import LoadLogic.

From Huma Require Import HumaDutStqFastPath HumaDutStqFastTypeQBFwdRoute HumaDutStqFastHistory
 HumaDutStateNextProducer HumaDutCsrPathPendingSource HumaDutArbProducer
 HumaDutStqFastTypeQBDProducer.

From Huma Require Import HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldGrant
 HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBHeldData HumaDutStqFastGate
 HumaDutStqDataLive HumaDutWbRobCommit HumaDutArbInteger HumaDutArbReplay HumaDutStqDataPath HumaDutBus.
Module StqFastTypeQBHeldTime.
Import StqFastTypeQBFwdRoute StqFastHistory StqFastTypeQBFwdTime StqFastTypeQBHeldWalk StqFastGate StqDataPath Bus.
Definition once (s:nat->IFF) k a t :=
 (forall p, (k<=p<t)%nat -> busy (fst(s p)) a ->
   fast (fst(s k)) a=true /\ single (fst(s p)) a /\
   (forall q,(p<q<t)%nat -> ~busy (fst(s q)) a)) /\
 (fast (fst(s k)) a=true -> forall p,k=S p -> ~busy (fst(s p)) a).
Definition completion (s:nat->IFF) k a t :=
 forall i,(4<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 schedule s k t i.
Definition ready env (s:nat->IFF) k t := forall p,(k<=p<t)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 /\ flag (fst(s p)) 89879=false.
Lemma occupied d st a c : observed d st -> grant st c ->
 StqDataMerge.hit st a c=true -> busy st a.
Proof.
 intros H (w&l&r&M&C&D) G.
 pose proof (proj1 (StqFastPath.packet _ _ _ _ _ _ _ H M C G)) as Y.
 eexists _,_. left. exists w,l,r. exact (conj M (conj D (conj Y (conj eq_refl eq_refl)))).
Qed.
Lemma next s k a t p : once s k a t -> (k<=p<t)%nat ->
 fast (fst(s p)) a=true -> busy (fst(s p)) a -> window s p a t.
Proof.
 intros [A B] M F T. destruct (A p M T) as [Y [U V]]. split.
 - intros q Q Z. split;[|exact F]. destruct (Nat.eq_dec q p);[assumption|].
   exfalso. exact (V q ltac:(lia) Z).
 - intros _. split;[exact U|]. intros q Q Z.
   destruct (Nat.eq_dec p k) as [->|N];[exact (B Y q Q Z)|].
   exact (proj2 (proj2 (A q ltac:(lia) Z)) p ltac:(lia) T).
Qed.
Lemma miss s k a t :
 once s k a t -> fast (fst(s k)) a=false -> window s k a t.
Proof.
 intros [A _] F. split;[|congruence]. intros p P V. destruct (A p P V). congruence.
Qed.
Theorem replay init env s k a t c :
 DutTrace.legal init env s t -> a<>0 -> ready env s k t -> active s k t ->
 once s k a t -> completion s k a t ->
 In c live_producers -> StqDataMerge.hit (fst(s k)) a c=true ->
 StqDataMerge.read (fst(s k)) 32 (StqDataPath.x c) = ArbReplay.replay s a t.
Proof.
 intros L NZ R A O W M G.
 apply In_nth with (d:=Producer None (Tap 0 1 None 0 0) None) in M as [i [N E]].
 change (feed i=c) in E. subst c. change (i<27)%nat in N.
 assert (B:(4<=i)%nat).
 { do 4 (destruct i as [|i];[discriminate G|]). lia. }
 destruct (walk _ _ _ _ _ _ _ L (fun p P => proj1 (R p P)) (W i ltac:(lia) G) G)
  as (q&Y&P&H&T).
 destruct (R q Y) as [U F].
 pose proof (StqDataTag.prefix _ _ _ _ q L ltac:(lia)) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d D].
 pose proof (StqFastTypeQBHeldGrant.arrive _ _ _ _ D
  (WbRobCommit.running _ _ _ _ Q U) F N P H) as J.
 assert (X:fast (fst(s q)) a=true).
 { apply existsb_exists. exists (feed i). split;[apply nth_In;exact N|exact H]. }
 pose proof (next _ _ _ _ _ O Y X (occupied _ _ _ _ D J H)) as V.
 pose proof (immediate _ _ _ _ _ _ _ L (proj2 Y) NZ V X J H) as I.
 rewrite <-T. symmetry. exact (StqFastHistory.value _ _ _ _ _ _ _ L (proj2 Y)
  (fun n K => A n ltac:(lia)) I H).
Qed.
End StqFastTypeQBHeldTime.
