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

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineWriteStampPair.
Import PipelineWriteStampPair.

From Huma Require Import HumaDutPipelineEpochLaunch HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineWriteContest.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochFirst HumaDutPipelineEpochReply HumaDutPipelineWriteRs
 HumaDutPipelineWriteCache HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
Module PipelineEpochBefore.
Import PipelineEpochReply ReadZero.
Definition earlier env s q i k:=exists u p m,
 (14<=p<18 /\ u<k)%nat /\ normal env s q p u k /\
 1<=m /\ count s q u k=16*m /\ 32*m<=Z.of_nat (k-u) /\
 (p=i -> flag (fst(s k)) (id (PipelineWriteCache.hit i))=true).
Theorem origin init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> PipelineWriteStampPair.ordered env s q j k r i l ->
 (32<r-k)%nat \/ flag (fst(s k)) (id (PipelineWriteCache.hit i))=true \/
 (i=17%nat /\ flag (fst(s k)) 177355=true /\ flag (fst(s(Nat.pred k))) 177400=true) \/
 earlier env s q i k.
Proof.
 intros L N Q O. destruct (PipelineEpochFirst.required _ _ _ _ _ _ _ _ _ L N Q O) as [T|[T E]];[auto|right].
 destruct O as ([I [_ [_ [K J]]]]&X&Y&[B [C [G _]]]&_).
 destruct k as [|k];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q E) as [p [P A]].
 destruct (prior _ _ _ _ _ _ U P A) as [[u V]|[Z [D [R W]]]].
 - pose proof V as (F&[M _]&S0&G0&A0&Pw).
   destruct (Nat.eq_dec u (S k)) as [->|Y0].
   + pose proof (PipelineWriteContest.one _ _ _ _ L N i p q (S k) ltac:(lia) C S0). subst p. auto.
   + right;right.
     pose proof (PipelineEpochLaunch.fired _ _ _ k q i U ltac:(intros a b W;apply N;lia) Q I C G) as V1.
     destruct (PipelineEpochCount.wrap _ _ _ _ q u k L Q ltac:(lia) A0 V1) as (m&R&D&_).
     exists u,p,m. split;[lia|]. split;[exact V|]. split;[exact R|]. split;[exact D|].
     split;[|intros ->;exact F]. destruct u as [|u];[lia|].
     pose proof (PipelineEpochLaunch.fired _ _ _ u q p (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia))
       ltac:(intros a b W;apply N;lia) Q P S0 G0) as V0.
     pose proof (PipelineEpochWrap.bounded _ _ _ _ q u (S k) L N ltac:(lia) Q
       ltac:(intros;apply Pw;lia) V0). lia.
 - assert (A0:PipelineWriteContest.claimed env s p q (S k)).
   { split;[lia|]. exact (conj (proj1 (proj2 C)) W). }
   pose proof (PipelineWriteContest.one _ _ _ _ L N i p q (S k) ltac:(lia) C A0).
   right;left. exact (conj (eq_trans H0 Z) (conj D R)).
Qed.
End PipelineEpochBefore.
