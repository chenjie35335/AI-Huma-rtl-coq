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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochInterval HumaDutPipelineEpochLaunch
 HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochGap.
From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineWriteWindow HumaDutPipelineWriteContest
 HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutPipelineEpochResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutFrame.

From Huma Require Import HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

Import PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineWriteKilled
 HumaDutPipelineWriteService HumaDutPipelineWriteCross.
Import PipelineEpochThird.

Module PipelineEpochStart.
Definition stalled env s q k t:=exists u,(k<=u<t)%nat /\ NpcDeepLdFlush.killed (fst(s u)) q=true /\
 MatchDecodeBus.powered (env u)=true /\ LdOwnerUpdate.allocated (fst(s t)) q=true /\
 PipelineWriteService.profile s u t q /\ (k+5<=t)%nat.
Lemma first init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 ordered env s q j k r i l -> tracked s q j i k ->
 exists t,(k<=t<r)%nat /\ quiet s q k t /\ (past env s q i k t \/ stalled env s q k t).
Proof.
 intros L N Q O Tr.
 destruct O as ([I [J [D [K R]]]]&X&Y&Src&Src2&_&Age).
 assert (Power:forall u,(k<=S u<=S j)%nat -> MatchDecodeBus.powered (env u)=true).
 { intros u U;exact (PipelineEpochInterval.powered _ _ _ _ _ _ _ u L I X (proj1 Src) U). }
 pose proof (proj1 (proj2 Src)) as Claim.
 destruct (PipelineWriteContest.dc _ _ _ _ L N i q k ltac:(lia) Q Claim) as [V C].
 pose proof (proj1 (PipelineWriteContest.dc _ _ _ _ L N l q r ltac:(lia) Q (proj1 (proj2 Src2)))) as V2.
 destruct (PipelineWriteCross.earlier s k r q
   (PipelineWriteWindow.crossing _ _ _ _ L N k r q ltac:(lia) Q V C V2)) as (t&T&A&Stable).
 assert (W:quiet s q k t).
 { intros b B. split.
   - destruct (LdOwnerUpdate.allocated _ _) eqn:E;[exfalso;exact (Stable b B (or_intror E))|reflexivity].
   - destruct (PipelineEpochStep.launch _ _) eqn:E;[|reflexivity].
     destruct (Nat.eq_dec b k) as [->|Z].
     + pose proof (PipelineEpochThird.sent _ _ _ _ q k i L Q ltac:(lia) Claim) as Prev.
       destruct k as [|k];[lia|]. cbn [Nat.pred] in Prev.
       pose proof (PipelineEpochGap.spacing _ _ _ k q (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia))
         ltac:(intros a c F;apply N;lia) ltac:(lia) Q (Power k ltac:(lia)) (Power (S k) ltac:(lia))) as U.
       unfold pulse in U. rewrite E,Prev in U.
       destruct (LdOwnerUpdate.allocated (fst(s k)) q),(LdOwnerUpdate.allocated (fst(s(S k))) q);cbn [Z.b2z] in U;lia.
     + destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L ltac:(lia))) as [d H].
       destruct (PipelineEpochLaunch.source _ _ _ H Q E) as (z&F&M&G).
       pose proof (PipelineEpochResident.occupied _ _ _ _ z
         (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia))
         ltac:(intros a c U;apply N;lia) ltac:(lia) F M) as U.
       unfold NpcDeepLdIqLsuPairs.index in U. rewrite G in U.
       assert (Busy:NpcDeepLdState.busy (fst(s b)) q=true).
       { unfold NpcDeepLdState.busy. rewrite negb_true_iff,Z.eqb_neq. unfold NpcDeepLdKeep.state in U. lia. }
       destruct (PipelineWriteWindow.walk _ _ _ _ L N k b q ltac:(lia) Q (or_intror (conj V C)) Busy)
         as [(a&J0&M0)|[_ W0]].
       * exfalso;exact (Stable a ltac:(lia) M0).
       * specialize (W0 ltac:(lia)). lia. }
 exists t. split;[exact T|]. split;[exact W|]. destruct A as [A|A].
 - left. exact (earlier init env s j q k i t L N Q I Src Tr ltac:(lia) W A).
 - right. destruct (PipelineWriteKilled.forced _ _ _ _ k t q L N ltac:(lia) Q V C Stable A) as (u&G&[B|B]).
   + pose proof (Power u ltac:(lia)) as P.
     pose proof (PipelineWriteService.limit _ _ _ _ q u t L N Q ltac:(lia) P A B) as F.
     exists u. refine (conj G (conj B (conj P (conj A (conj F _))))).
     destruct F as (a&f&c&[Y0 _]&_&F&_). lia.
   + rewrite (Power u ltac:(lia)) in B. discriminate.
Qed.
End PipelineEpochStart.
