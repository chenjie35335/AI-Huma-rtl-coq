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

From Huma Require Import HumaDutPipelineWriteFault.

From Huma Require Import HumaDutPipelineWriteCurrent HumaDutPipelineWriteResource
 HumaDutPipelineWriteBurstTrace HumaDutPipelineWriteEpisode HumaDutStqFastTypeQPlain
 HumaDutWbRobRetained HumaDutStateNextProducer.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap HumaDutPipelineEpochBank.
Import PipelineEpochWrap PipelineEpochBank PipelineWriteResource PipelineWriteCurrent.
Module PipelineEpochCost.
Definition toll s i k b n:=exists xs,NoDup xs /\ List.length xs=n /\
 forall t,In t xs -> (k<=t<b)%nat /\ contention s i k t.
Lemma count s i k j n : burden s i k j -> (k+3*n<=j)%nat -> toll s i k (k+3*n)%nat n.
Proof.
 intros B. induction n as [|n IH];intro T.
 - exists []. split;[constructor|]. split;[reflexivity|intros t X;contradiction].
 - destruct (IH ltac:(lia)) as (xs&D&E&Y). destruct (B (k+3*n)%nat ltac:(lia)) as (t&M&W).
   exists (t::xs). split.
   + constructor;[intro H;pose proof (proj1 (Y t H));lia|exact D].
   + split;[cbn;lia|]. intros a [<-|H];[split;[lia|exact W]|].
     destruct (Y a H) as [A Z]. split;[lia|exact Z].
Qed.
Definition schedule s q i k r:=exists m,1<=m /\ PipelineEpochCount.count s q k r=16*m /\
 toll s i k (Nat.pred r) (10*Z.to_nat m)%nat.
Definition conflict env s q j:=exists k r i l,
 PipelineWriteStampPair.ordered env s q j k r i l /\ laps s q j k r /\
 burden s i k j /\ burden s l r j /\ schedule s q i k r.
Lemma charge init env s q j :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 banks s q (S j) -> all_live (fst(s(S j))) q -> conflict env s q j.
Proof.
 intros L N Q B V.
 destruct (PipelineWriteStampPair.histories _ _ _ _ _ L N B V) as (k&r&i&l&O&X&Y).
 pose proof (elapsed _ _ _ _ _ _ _ _ _ L N Q O) as E.
 pose proof O as ([I [U [_ [_ J]]]]&F&G&H&D&_).
 pose proof (period _ _ _ _ _ _ _ L I X F (proj1 H)) as A.
 pose proof (period _ _ _ _ _ _ _ L U Y G (proj1 D)) as C.
 exists k,r,i,l. refine (conj O (conj E (conj A (conj C _)))).
 destruct E as [(m&R&Z&W) _]. exists m. split;[exact R|]. split;[exact Z|].
 destruct (count _ _ _ _ (10*Z.to_nat m)%nat A ltac:(lia)) as (xs&P&T&A0).
 exists xs. split;[exact P|]. split;[exact T|].
 intros t M. destruct (A0 t M) as [T0 E]. split;[lia|exact E].
Qed.
Import StateNextProducer PipelineWriteFault PipelineWriteBurstTrace PipelineWriteEpisode.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ burst env s q (S j) /\ episode env s q (S j) /\
 (mismatch s p n a x y \/ all_live (fst(s(S j))) q /\ conflict env s q j)).
Proof.
 intros L N T A X Y.
 destruct (PipelineWriteCurrent.classify _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D [E|(j&q&J&F&O&W&R&U)]].
 - exact (conj D (or_introl E)).
 - split;[exact D|]. right. exists j,q. refine (conj J (conj F (conj O (conj W (conj R _))))).
   destruct U as [U|U];[left;assumption|right]. split;[exact U|].
   destruct O as (k&r&i&l&t&u&_&_&_&_&_&_&_&_&_&B).
   exact (charge _ _ _ _ j (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros b c H;apply N;lia) (proj1 (proj2 (proj2 (proj2 (proj2 F))))) B U).
Qed.
End PipelineEpochCost.
