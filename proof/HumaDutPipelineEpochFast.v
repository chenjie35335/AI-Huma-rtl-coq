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

From Huma Require Import HumaDutPipelineWriteDc HumaDutPipelineWriteContest.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochReply HumaDutPipelineWriteRs.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteRsMux.

From Huma Require Import HumaDutPipelineEpochThird.
Import PipelineEpochThird.

From Huma Require Import HumaDutPipelineEpochRate HumaDutPipelineEpochDelay.

Import PipelineEpochRate.

From Huma Require Import HumaDutPipelineEpochRapid.

Module PipelineEpochFast.
Definition prompt env s q u:=PipelineWriteDc.returned (fst(s(S u))) q=true /\
 exists p,(14<=p<18)%nat /\ PipelineWriteRsMux.response (fst(s(S u))) q p /\
 ((PipelineWriteContest.claimed env s p q (S u) /\
  (normal env s q p (S u) (S u) \/
   (p=17%nat /\ flag (fst(s(S u))) 177355=true /\ flag (fst(s u)) 177400=true))) \/
  (exists v,(1<v<S u)%nat /\ normal env s q p v (S u) /\ lap40 s q v (S u))).
Lemma reply init env s h q u :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (0<u /\ u+3<h)%nat -> (forall t,(u<=t<u+3)%nat -> MatchDecodeBus.powered (env t)=true) ->
 sent s q u=true -> alloc s q (u+3)%nat=true -> prompt env s q u.
Proof.
 intros L N Q T P F A. replace (u+3)%nat with (S(S(S u))) in A by lia.
 assert (E:PipelineWriteDc.returned (fst(s(S u))) q=true).
 { destruct (PipelineWriteDc.returned _ _) eqn:X;[reflexivity|].
   pose proof (PipelineEpochDelay.quiet _ _ _ u q (WbRobRetained.prefix _ _ _ _ (S(S(S(S u)))) L ltac:(lia))
    ltac:(intros a b M;apply N;lia) ltac:(lia) Q (P u ltac:(lia)) (P (S u) ltac:(lia))
    (P (S(S u)) ltac:(lia)) F X) as Z.
   pose proof (PipelineEpochRapid.fresh _ _ _ A). lia. }
 split;[exact E|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q E) as [p [I B]].
 exists p. split;[exact I|]. split;[exact B|].
 destruct (prior _ _ _ _ _ _ U I B) as [[v D]|[J [W [R Z]]]].
 - pose proof D as (_&[V _]&C&_&Y&G).
   destruct (Nat.eq_dec v (S u)) as [->|K].
   + left. exact (conj C (or_introl D)).
   + right. exists v. split;[lia|]. split;[exact D|].
     exact (PipelineEpochThird.gap _ _ _ _ q v (S u) L N Q ltac:(lia) G Y
       (PipelineEpochThird.sent _ _ _ _ q v p L Q ltac:(lia) C) F).
 - left. split;[split;[lia|exact (conj (P u ltac:(lia)) Z)]|].
   right. exact (conj J (conj W R)).
Qed.
End PipelineEpochFast.
