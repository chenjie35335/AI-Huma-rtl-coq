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

From Huma Require Import HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutNpcDeepLdFlush.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource.

Import PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineWriteService
 HumaDutPipelineEpochCost.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochStart HumaDutPipelineEpochBudget
 HumaDutPipelineEpochRate HumaDutPipelineWriteCount.
Import PipelineEpochStart PipelineEpochBudget.

Module PipelineEpochDebit.
Import PipelineEpochRate.
Definition spent s q a b:=rapid s q (Nat.pred b)-rapid s q a.
Lemma exact_after init env s h q t r m :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (0<t<r /\ r<=h)%nat -> (forall u,(t<=u<r)%nat -> MatchDecodeBus.powered (env u)=true) ->
 1<=m -> count s q t r=16*m -> LdOwnerUpdate.allocated (fst(s t)) q=true ->
 sent s q (Nat.pred r)=true -> 48*m<=Z.of_nat (r-t)+3+spent s q t r.
Proof.
 intros L N Q T P M E A F. destruct r as [|r];[lia|]. cbn [Nat.pred] in F.
 assert (U:(S t<r)%nat) by (pose proof (range s q t (S r) ltac:(lia));lia).
 assert (X:1<=pulse (fst(s t)) q).
 { unfold pulse. rewrite A. destruct (PipelineEpochStep.launch _ _);cbn;lia. }
 assert (Y:1<=pulse (fst(s r)) q).
 { unfold sent in F. unfold pulse. rewrite F. destruct (LdOwnerUpdate.allocated (fst(s r)) q);cbn;lia. }
 pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q t ltac:(lia) (P t ltac:(lia)) (P (S t) ltac:(lia))) as G.
 pose proof (limits (fst(s(S t))) q).
 pose proof (sum s q _ _ _ L N Q t r ltac:(lia) ltac:(intros;apply P;lia) X Y) as Z.
 rewrite F in Z. unfold spent. cbn [Nat.pred].
 unfold count in Z,E. change (total s q (S t)) with (total s q t+pulse (fst(s t)) q) in Z.
 destruct (sent s q t);cbn [Z.b2z] in Z;lia.
Qed.
Definition detail s q k t r i:=exists u m,(k<=u<t)%nat /\
 NpcDeepLdFlush.killed (fst(s u)) q=true /\ PipelineWriteService.profile s u t q /\
 1<=m /\ count s q k r=16*m /\
 40*m+Z.of_nat (t-k)<=Z.of_nat (r-k)+2 /\
 48*m+Z.of_nat (t-k)<=Z.of_nat (r-k)+3+spent s q t r /\
 Z.of_nat (PipelineWriteCount.need s u q)+6*(40*m+2+Z.of_nat (u-k))<=6*Z.of_nat (r-k) /\
 PipelineEpochCost.toll s i k (Nat.pred r) (13*Z.to_nat m+1)%nat.
Theorem necessary init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k ->
 exists t,(k<=t<r)%nat /\ quiet s q k t /\
 (past env s q i k t \/ (stalled env s q k t /\ detail s q k t r i)).
Proof.
 intros L N Q O Tr.
 destruct (cost _ _ _ _ _ _ _ _ _ L N Q O Tr) as (t&T&W&[Y|[Y (m&M&E&D&G)]]).
 - exists t. auto.
 - exists t. split;[exact T|]. split;[exact W|]. right. split;[exact Y|].
   destruct O as ([I [J [_ [K R]]]]&X&_&Src&Src2&_).
   assert (Power:forall u,(t<=u<r)%nat -> MatchDecodeBus.powered (env u)=true).
   { intros u U;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ u L I X (proj1 Src) ltac:(lia)). }
   pose proof (silent s q k t ltac:(lia) W) as Z.
   assert (E0:count s q t r=16*m) by (unfold count in *;lia).
   pose proof (bound _ _ _ _ q t r m L N Q ltac:(lia) Power M E0) as A.
   destruct Y as (u&U&V&_&C&B&F).
   pose proof (exact_after _ _ _ _ q t r m L N Q ltac:(lia) Power M E0 C
      (PipelineEpochThird.sent _ _ _ _ q r l L Q ltac:(lia) (proj1 (proj2 Src2)))) as Y.
   exists u,m. refine (conj U (conj V (conj B (conj M (conj E (conj _ (conj _ (conj _ G)))))))).
   + lia.
   + lia.
   + destruct B as (a&f&b&[H _]&_&J0&[B1 B2]). lia.
Qed.
End PipelineEpochDebit.
