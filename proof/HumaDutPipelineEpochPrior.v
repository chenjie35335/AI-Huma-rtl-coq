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

From Huma Require Import HumaDutPipelineEpochLaunch HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineWriteDc HumaDutPipelineWriteContest.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochReply HumaDutPipelineWriteRs HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty
 HumaDutPipelineWriteStampSource HumaDutPipelineWriteFourth HumaDutPipelineRetryCause
 HumaDutPipelineWriteAgain HumaDutPipelineWriteValid HumaDutReadRoute HumaDutPipelineWriteBits
 HumaDutStqFastTypeQBHeldFeedback.
Import ReadZero PipelineWriteStampSource PipelineEpochReply.
Module PipelineEpochPrior.
Lemma shared init env s q j i k :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> source env s q j i k -> tracked s q j i k ->
 (k<S j)%nat -> i=17%nat -> flag (fst(s(Nat.pred k))) 177400=false.
Proof.
 intros L I [[[T _] _] [_ [F _]]] [A W] K E.
 destruct k as [|k];[lia|]. pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as U.
 destruct (W (S k) ltac:(lia)) as [[[V _] _]|[_ [[_ P] _]]].
 - destruct (Frame.at_edge _ _ _ _ U) as [d H].
   destruct (PipelineWriteAgain.verify _ I) as (_&M&_&R&_&_&_&_&O&_).
   destruct (PipelineRetryCause.check _ I) as (_&_&_&C&_).
   pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ M (width_of _ _ _ R) (width_of _ _ _ C) (A K))) as X.
   rewrite (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ C (PipelineWriteBits.tap7 _ _ _ _ H I O))) in X.
   unfold PipelineWriteValid.waiting in V. rewrite V in X. discriminate.
 - exact (PipelineWriteFourth.actual _ _ _ _ _ _ U I P F E).
Qed.
Definition older env s q i k:=exists u p m,
 (14<=p<18 /\ u<k /\ p<>i)%nat /\ normal env s q p u k /\
 1<=m /\ count s q u k=16*m /\ 40*m<=Z.of_nat (k-u).
Theorem origin init env s j q k i :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> (14<=i<18)%nat -> source env s q j i k -> tracked s q j i k -> (k<S j)%nat ->
 PipelineWriteDc.returned (fst(s k)) q=true -> older env s q i k.
Proof.
 intros L N Q I Source Tr K E.
 pose proof (absent _ _ _ _ _ _ _ L I Tr K) as Miss.
 pose proof (shared _ _ _ _ _ _ _ L I Source Tr K) as Shared.
 destruct Source as [[[T _] _] [C [G _]]].
 destruct k as [|k];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q E) as [p [P A]].
 destruct (prior _ _ _ _ _ _ U P A) as [[u V]|[Z [D [R W]]]].
 - pose proof V as (F&[M _]&S0&G0&A0&Pw).
   destruct (Nat.eq_dec u (S k)) as [->|Y0].
   + pose proof (PipelineWriteContest.one _ _ _ _ L N i p q (S k) ltac:(lia) C S0). subst p. congruence.
   + 
     pose proof (PipelineEpochLaunch.fired _ _ _ k q i U ltac:(intros a b W;apply N;lia) Q I C G) as V1.
     destruct (PipelineEpochCount.wrap _ _ _ _ q u k L Q ltac:(lia) A0 V1) as (m&R&D&_).
     exists u,p,m. split;[split;[exact P|split;[lia|intro;subst p;congruence]]|]. split;[exact V|]. split;[exact R|]. split;[exact D|].
     destruct u as [|u];[lia|].
     pose proof (PipelineEpochLaunch.fired _ _ _ u q p (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia))
       ltac:(intros a b W;apply N;lia) Q P S0 G0) as V0.
     refine (PipelineEpochFive.distance _ _ _ _ _ L N Q u (S k) m ltac:(lia)
       ltac:(intros;apply Pw;lia) _ V0 R D).
     intros t T0 H0. exact (PipelineEpochNonempty.safe _ _ _ _ _
       (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia)) ltac:(intros a b W;apply N;lia)
       ltac:(lia) Q (Pw t ltac:(lia)) (Pw (S t) ltac:(lia)) H0).
 - assert (A0:PipelineWriteContest.claimed env s p q (S k)).
   { split;[lia|]. exact (conj (proj1 (proj2 C)) W). }
   pose proof (PipelineWriteContest.one _ _ _ _ L N i p q (S k) ltac:(lia) C A0).
   pose proof (Shared (eq_trans H0 Z)). cbn [Nat.pred] in *. congruence.
Qed.
End PipelineEpochPrior.
