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
From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineEpochTight HumaDutPipelineWriteWindow HumaDutPipelineWriteDc
 HumaDutPipelineWriteContest HumaDutPipelineWriteCool HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdIqLsuBack
 HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutPipelineEpochResident HumaDutNpcDeepLdIqLsuPairs
 HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochFirst HumaDutPipelineEpochReply HumaDutPipelineWriteRs
 HumaDutPipelineWriteCache HumaDutReadZero HumaDutBus HumaDutPipelineWriteHistory.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty HumaDutPipelineWriteStampSource
 HumaDutPipelineWriteStampTrail HumaDutPipelineWriteFourth HumaDutPipelineRetryCause HumaDutPipelineWriteAgain
 HumaDutPipelineWriteValid HumaDutReadRoute HumaDutPipelineWriteBits HumaDutStqFastTypeQBHeldFeedback.
Import Bus ReadZero PipelineWriteStampSource PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteFeedback HumaDutPipelineWriteHandoff HumaDutPipelineWriteSilent HumaDutPipelineWriteRsMux
 HumaDutPipelineEpochPrior HumaDutPipelineWritePort HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqS2Grant HumaDutPipelineWriteReq.
From Huma Require Import HumaDutEdge HumaDutPipelineEpochVector HumaDutPipelineEpochLogic HumaDutNpcDeepLdIqLsuStage
 HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqRpIssued.
From Huma Require Import HumaDutPipelineEpochConcurrent.
Import PipelineEpochConcurrent PipelineEpochWrap.

From Huma Require Import HumaDutPipelineEpochThird HumaDutPipelineWriteKilled HumaDutPipelineWriteService
 HumaDutPipelineWriteCross HumaDutPipelineEpochForty HumaDutPipelineEpochCost HumaDutPipelineEpochBank.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochStart HumaDutPipelineEpochBudget
 HumaDutPipelineEpochRate HumaDutPipelineWriteCount HumaDutPipelineEpochDelay.
Import PipelineEpochStart PipelineEpochBudget.

From Huma Require Import HumaDutPipelineEpochDistinct.
Import PipelineEpochRate.

From Huma Require Import HumaDutPipelineEpochDebit HumaDutPipelineEpochRapid.
Import PipelineEpochDebit.

From Huma Require Import HumaDutPipelineEpochPattern HumaDutPipelineEpochFast.
Import PipelineEpochFast PipelineEpochPattern.

From Huma Require Import HumaDutPipelineEpochRemote.
Import PipelineEpochRemote.

Module PipelineEpochPorts.
Definition direct s q a b x:=(a+5<=x<=b)%nat /\ short s q x=true /\ local_ s q (x-3)%nat.
Definition other env s q k i a b p:=exists x,(a+5<=x<=b)%nat /\ short s q x=true /\
 earlier env s q k i (x-3)%nat p.
Definition evidence env s q k i a b:=
 exists xs ps,NoDup xs /\ NoDup (i::ps) /\
 Z.of_nat (List.length xs+List.length ps)=rapid s q b-rapid s q a /\
 (List.length ps<=3)%nat /\
 (forall x,In x xs -> direct s q a b x) /\ (forall p,In p ps -> other env s q k i a b p).
Lemma gather init env s j q k i a b :
 DutTrace.legal init env s (S j) -> 0<=q<64 -> (14<=i<18 /\ k<=a<=b /\ b<=j)%nat ->
 (forall x,(a<x<=b)%nat -> short s q x=true ->
   (a+5<=x)%nat /\ (local_ s q (x-3)%nat \/ exists p,earlier env s q k i (x-3)%nat p)) ->
 evidence env s q k i a b.
Proof.
 intros L Q T F.
 assert (G:forall c,(a<=c<=b)%nat ->
  exists xs ps,NoDup xs /\ NoDup ps /\
  Z.of_nat (List.length xs+List.length ps)=rapid s q c-rapid s q a /\
  (forall x,In x xs -> direct s q a c x) /\ (forall p,In p ps -> other env s q k i a c p)).
 { induction c as [|c IH];intros C.
   - assert (D:a=0%nat) by lia. exists [],[]. split;[constructor|]. split;[constructor|].
     split;[rewrite D;cbn [List.length];lia|]. split;intros;contradiction.
   - destruct (Nat.eq_dec a (S c)) as [D|D].
     + exists [],[]. split;[constructor|]. split;[constructor|].
       split;[rewrite D;cbn [List.length];lia|]. split;intros;contradiction.
     + destruct (IH ltac:(lia)) as (xs&ps&X&P&E&A&B).
       assert (A0:forall x,In x xs -> direct s q a (S c) x).
       { intros x M. destruct (A _ M) as [H W]. split;[lia|exact W]. }
       assert (B0:forall p,In p ps -> other env s q k i a (S c) p).
       { intros p M. destruct (B _ M) as (x&H&W). exists x. split;[lia|exact W]. }
       destruct (short s q (S c)) eqn:R.
       * assert (Y:rapid s q (S c)=rapid s q c+1) by (cbn [rapid];rewrite R;reflexivity).
         destruct (F (S c) ltac:(lia) R) as [U [J|[p J]]].
         -- exists (S c::xs),ps. split.
            ++ constructor;[intros V;pose proof (proj1 (A _ V));lia|exact X].
            ++ split;[exact P|]. split;[cbn [List.length];lia|]. split;[|exact B0].
               intros x [<-|V];[split;[lia|auto]|exact (A0 _ V)].
         -- exists xs,(p::ps). split;[exact X|]. split.
            ++ constructor;[|exact P]. intro V. destruct (B _ V) as (x&H&_&W).
               exact (distinct init env s j q k i (x-3)%nat (S c-3)%nat p L Q ltac:(lia) W J).
            ++ split;[cbn [List.length];lia|]. split;[exact A0|].
               intros z [<-|V];[exists (S c);split;[lia|auto]|exact (B0 _ V)].
       * assert (Y:rapid s q (S c)=rapid s q c) by (cbn [rapid];rewrite R;cbn [Z.b2z];lia).
         exists xs,ps. split;[exact X|]. split;[exact P|]. split;[lia|auto]. }
 destruct (G b ltac:(lia)) as (xs&ps&X&P&E&A&B).
 assert (D:NoDup (i::ps)).
 { constructor;[|exact P]. intro J. destruct (B _ J) as (y&_&_&[_ V]&_). exact (V eq_refl). }
 assert (I:incl (i::ps) (seq 14 4)).
 { intros p W. apply in_seq. destruct W as [<-|V];[lia|].
   destruct (B _ V) as (y&_&_&[J _]&_). lia. }
 pose proof (NoDup_incl_length D I) as U. rewrite seq_length in U. cbn [List.length] in U.
 exists xs,ps. split;[exact X|]. split;[exact D|]. split;[exact E|]. split;[lia|auto].
Qed.
End PipelineEpochPorts.
