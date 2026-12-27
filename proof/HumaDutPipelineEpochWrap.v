From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteFault.

From Huma Require Import HumaDutPipelineWriteCurrent HumaDutPipelineWriteResource
 HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode HumaDutStqFastTypeQPlain
 HumaDutWbRobRetained HumaDutStateNextProducer.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
Module PipelineEpochWrap.
Import PipelineWriteResource PipelineWriteCurrent.
Lemma bounded init env s h q a b :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (0<a<b /\ b<=h)%nat -> 0<=q<64 ->
 (forall t,(a<=t<b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 PipelineEpochStep.launch (fst(s a)) q=true ->
 2*count s q (S a) b<=Z.of_nat (b-S a).
Proof.
 intros L N T Q R V.
 pose proof (PipelineEpochGap.density _ _ _ _ _ _ _ L N T Q R V) as B.
 destruct b as [|b];[lia|]. cbn [Nat.pred] in B.
 destruct (Nat.eq_dec a b) as [->|D];[unfold count;lia|].
 destruct b as [|b];[lia|].
 pose proof (PipelineEpochGap.spacing _ _ _ _ q (WbRobRetained.prefix _ _ _ _ (S(S b)) L ltac:(lia))
   ltac:(intros x y W;apply N;lia) ltac:(lia) Q (R b ltac:(lia)) (R (S b) ltac:(lia))) as E.
 pose proof (limits (fst(s b)) q). lia.
Qed.
Definition quiet (s:nat->IFF) q a b:=forall t,(a<=t<b)%nat ->
 LdOwnerUpdate.allocated (fst(s t)) q=false /\ PipelineEpochStep.launch (fst(s t)) q=false.
Lemma none s q a b : count s q a b=0 -> quiet s q a b.
Proof.
 intros E t T. pose proof (range s q a t ltac:(lia)). pose proof (range s q (S t) b ltac:(lia)).
 unfold count in *. cbn [total] in *. assert (X:pulse (fst(s t)) q<=0) by lia.
 unfold pulse in X. destruct (LdOwnerUpdate.allocated _ _),(PipelineEpochStep.launch _ _);cbn in X;lia.
Qed.
Definition laps s q j k r:=
 (exists m,1<=m /\ count s q k r=16*m /\ 32*m<=Z.of_nat (r-k)) /\
 (quiet s q r (S j) \/ exists m,1<=m /\ count s q r (S j)=16*m /\ 32*m<=Z.of_nat (S j-r)).
Definition wrapped env s q j:=exists k r i l,PipelineWriteStampPair.ordered env s q j k r i l /\ laps s q j k r.
Lemma elapsed init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteStampPair.ordered env s q j k r i l -> laps s q j k r.
Proof.
 intros L N Q ([I [U [D [T J]]]]&X&Y&[B [C [G _]]]&[_ [M [V [_ A]]]]&_&E).
 destruct k as [|k];[lia|]. destruct r as [|r];[lia|].
 assert (P:forall t,(k<=t<S j)%nat -> MatchDecodeBus.powered (env t)=true)
  by (intros t Yt;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ t L I X B ltac:(lia))).
 pose proof (PipelineEpochLaunch.fired _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q I C G) as F.
 pose proof (PipelineEpochLaunch.fired _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S r) L ltac:(lia))
   ltac:(intros a b W;apply N;lia) Q U M V) as H.
 split.
 - destruct (wrap _ _ _ _ q (S k) r L Q ltac:(lia) E H) as (m&R&Z&_).
   pose proof (bounded _ _ _ _ q k (S r) L N ltac:(lia) Q ltac:(intros;apply P;lia) F).
   exists m. split;[exact R|]. split;[exact Z|lia].
 - pose proof (bounded _ _ _ _ q r (S j) L N ltac:(lia) Q ltac:(intros;apply P;lia) H).
   destruct (lap _ _ _ _ q (S r) (S j) L Q ltac:(lia) A) as [m Z].
   pose proof (range s q (S r) (S j) J).
   destruct (Z.eq_dec m 0) as [W|W];[left;apply none;lia|right;exists m;lia].
Qed.
Import StateNextProducer PipelineWriteFault PipelineWriteBurstTrace PipelineWriteEpisode.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ all_live (fst(s(S j))) q /\ wrapped env s q j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineWriteStampPair.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj R _))))).
   destruct U as [U|[U (k&r&i&l&Z)]];[left;assumption|right]. split;[exact U|].
   exists k,r,i,l. split;[exact Z|].
   exact (elapsed _ _ _ j _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros b c H;apply N;lia) (proj1 (proj2 (proj2 (proj2 (proj2 F))))) Z).
Qed.
End PipelineEpochWrap.
