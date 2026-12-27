From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutMatchDispatch.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchPath HumaDutStq.

Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQLink.

From Huma Require Import HumaDutRobDoneDispatch.

From Huma Require Import HumaDutWbRobIngress.

From Huma Require Import HumaDutStqFastTypeQLink.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqDataStage HumaDutStqDataSelect HumaDutStqDataIssue
 HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqDataStage.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutStqFastTypeQBPayloadStd HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDRow
 HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus.

From Huma Require Import HumaDutStqFastTypeQBDUnique HumaDutMatchDiagTrace HumaDutRobDoneDispatch.
From Huma Require Import HumaDutStqDataIssue HumaDutStqDataStage HumaDutStqDataSelect
 HumaDutStqFastTypeQBPayloadStd.
Module StqFastTypeQBDTags.

Import StqFastTypeQBPayloadAge StqFastTypeQBDHistory StqFastTypeQBStdSlots StqFastTypeQBDRow.
Module B := StqFastTypeQBStdBus.
Lemma indices i : (i<8)%nat ->
 B.field (compact i) 13 6=Some (Some (MatchDispatch.f16 (WbRobIngress.lane i))) /\
 exists t,B.field (compact i) 19 7=Some (Some t) /\ Bus.offset t=Some 0 /\
 Bus.key t=nth i RobDispatch.destination 0.
Proof.
 do 8 (destruct i;[intro;split;[reflexivity|eexists;split;[reflexivity|split;reflexivity]]|]);lia.
Qed.
Local Opaque compact.
Lemma read d st k : observed d st -> (k<8)%nat ->
 let v:=B.val st (compact k) in
 StqWrite.cut v 13 6=StqFastTypeQLink.lane st k /\ StqWrite.cut v 19 7=RobDispatch.index st k.
Proof.
 intros H K v. destruct (indices k K) as [A [t [X [Y Z]]]].
 destruct (proj1 (lane _ K)) as [U W].
 split;[exact (B.slice d st (compact k) 13 6 _ H U ltac:(lia) ltac:(lia) ltac:(lia) A)|].
 unfold v. rewrite (B.slice d st (compact k) 19 7 _ H U ltac:(lia) ltac:(lia) ltac:(lia) X).
 unfold B.read,pick. rewrite Y,Z. change (StqWrite.cut (word st (nth k RobDispatch.destination 0)) 0 7=RobDispatch.index st k).
 rewrite StqWrite.cut_zero by lia. reflexivity.
Qed.
Lemma field start env s j p t k a :
 DutTrace.legal start env s j -> StqDataIssue.supported p -> routed env s j p t k ->
 StqWrite.cut (word (fst (s j)) (Stq.id (StqDataStage.uop (StqDataSelect.lane p)))) (base a) (width a)=
 StqWrite.cut (B.val (fst (s (S t))) (compact k)) (shift a+base a) (width a).
Proof.
 intros L P X. pose proof X as [i [_ [_ [[U _] _]]]].
 apply Z.bits_inj. intro r. unfold StqWrite.cut.
 rewrite !MatchDiagTrace.slice_bits by (destruct a;cbn;lia).
 destruct ((r<?0)||(width a<=?r)) eqn:R;[reflexivity|].
 rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in R.
 rewrite (Z.add_comm r (base a)). replace (r+(shift a+base a)) with (shift a+(base a+r)) by lia. apply eq_true_iff_eq.
 pose proof (origin _ _ _ _ _ a r L ltac:(lia) P R) as D.
 unfold probe in D. rewrite D. split.
 - intros (u&l&G&Y). destruct (StqFastTypeQBDUnique.same _ _ _ _ _ _ _ _ _ L P X G) as [<- <-]. exact Y.
 - intro Y. exists t,k. exact (conj X Y).
Qed.
Theorem tags start env s j i m p t k :
 DutTrace.legal start env s j -> (m<j)%nat -> StqDataIssue.supported p ->
 StqFastTypeQBPayloadStd.identity s j i m p -> routed env s m p t k ->
 let st:=fst (s (S t)) in
 StqFastTypeQLink.lane st k=qid s j i /\ RobDispatch.index st k=rob s j i.
Proof.
 intros L M P [A D] X st. pose proof X as [n [_ [_ [[U _] [K _]]]]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (MatchPath.earlier _ _ _ _ m L ltac:(lia)) as O.
 destruct (read d st k H K) as [C V].
 split.
 - exact (eq_trans (eq_sym C) (eq_trans (eq_sym (field _ _ _ _ _ _ _ Slot O P X)) A)).
 - exact (eq_trans (eq_sym V) (eq_trans (eq_sym (field _ _ _ _ _ _ _ RobId O P X)) D)).
Qed.
End StqFastTypeQBDTags.
