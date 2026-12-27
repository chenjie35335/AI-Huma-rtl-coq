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
From Huma Require Import HumaDutPipelineEpochStep.

From Huma Require Import HumaDutPipelineEpochCount.
Import PipelineEpochCount.

From Huma Require Import HumaDutPipelineEpochWrap.
From Huma Require Import HumaDutPipelineWriteDc HumaDutPipelineWriteContest.
From Huma Require Import HumaDutFrame.
From Huma Require Import HumaDutPipelineEpochReply HumaDutPipelineWriteRs.

From Huma Require Import HumaDutPipelineEpochFive HumaDutPipelineEpochNonempty
 HumaDutPipelineWriteStampSource.
Import PipelineWriteStampSource PipelineEpochReply.
From Huma Require Import HumaDutPipelineWriteFeedback HumaDutPipelineWriteRsMux
 HumaDutPipelineEpochPrior.

From Huma Require Import HumaDutPipelineEpochConcurrent.
Import PipelineEpochConcurrent PipelineEpochWrap.
Module PipelineEpochThird.
Definition lap40 s q a b:=exists m,1<=m /\ count s q a b=16*m /\ 40*m<=Z.of_nat (b-a).
Lemma gap init env s h q a b :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (1<a<b /\ b<=h)%nat -> (forall t,(a<=S t<=b)%nat -> MatchDecodeBus.powered (env t)=true) ->
 age s q a=age s q b ->
 PipelineEpochStep.launch (fst(s(Nat.pred a))) q=true ->
 PipelineEpochStep.launch (fst(s(Nat.pred b))) q=true -> lap40 s q a b.
Proof.
 intros L N Q T P A F G. destruct a as [|a];[lia|]. destruct b as [|b];[lia|].
 destruct (wrap _ _ _ _ q (S a) b L Q ltac:(lia) A G) as (m&R&Z&_).
 exists m. split;[exact R|]. split;[exact Z|].
 refine (PipelineEpochFive.distance _ _ _ _ _ L N Q a (S b) m ltac:(lia)
   ltac:(intros;apply P;lia) _ F R Z).
 intros t T0 H0. exact (PipelineEpochNonempty.safe _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ (S(S(S t))) L ltac:(lia)) ltac:(intros x y W;apply N;lia)
   ltac:(lia) Q (P t ltac:(lia)) (P (S t) ltac:(lia)) H0).
Qed.
Lemma constant init env s h q a b :
 DutTrace.legal init env s h -> 0<=q<64 -> (0<a<=b /\ b<=h)%nat ->
 quiet s q a b -> age s q b=age s q a.
Proof.
 intros L Q T W.
 induction b as [|b IH];[lia|].
 destruct (Nat.eq_dec a (S b)) as [->|D];[reflexivity|].
 pose proof (PipelineEpochStep.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) Q) as E.
 destruct (W b ltac:(lia)) as [X Y]. rewrite X,Y in E.
 specialize (IH ltac:(lia) ltac:(unfold quiet;intros;apply W;lia)).
 rewrite <-IH. unfold age. rewrite E. cbn [Z.b2z]. rewrite !Z.add_0_r.
 destruct b as [|b];[lia|].
 rewrite (PipelineEpochStep.step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) Q).
 apply Z.mod_mod;lia.
Qed.
Lemma sent init env s h q a i :
 DutTrace.legal init env s h -> 0<=q<64 -> (14<=i<18 /\ a<=h)%nat ->
 PipelineWriteContest.claimed env s i q a -> PipelineEpochStep.launch (fst(s(Nat.pred a))) q=true.
Proof.
 intros L Q T [J [_ E]]. destruct a as [|a];[lia|].
 exact (triggered _ _ _ _ q i (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) Q ltac:(lia) E).
Qed.
Definition past env s q i k b:=exists p u,
 (14<=p<18 /\ p<>i /\ 1<u<k)%nat /\ PipelineWriteRsMux.response (fst(s b)) q p /\
 normal env s q p u b /\ age s q u=age s q k /\ lap40 s q u k.
Lemma earlier init env s j q k i b :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 0<=q<64 -> (14<=i<18)%nat -> source env s q j i k -> tracked s q j i k -> (k<=b<S j)%nat ->
 quiet s q k b -> PipelineWriteDc.returned (fst(s b)) q=true -> past env s q i k b.
Proof.
 intros L N Q I Source Tr T W E. pose proof Source as [[K _] [C _]]. destruct b as [|b];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S b) L ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 destruct (PipelineWriteRs.match_slot _ _ _ H Q E) as [p [P A]].
 assert (Ban:PipelineWriteFeedback.launch (fst(s b)) (fst(s(S b))) p q -> p=i /\ k=S b).
 { intro M. destruct (Nat.eq_dec k (S b)) as [Y|Y].
   - subst k. split;[|reflexivity].
     exact (PipelineWriteContest.one _ _ _ _ L N p i q (S b) ltac:(lia)
       (conj (proj1 K) (conj (proj1 (proj2 C)) M)) C).
   - pose proof (triggered _ _ _ _ q p U Q P M). rewrite (proj2 (W b ltac:(lia))) in H0. discriminate. }
 destruct (prior _ _ _ _ _ _ U P A) as [[u V]|[E0 [_ [G Z]]]].
 2:{ destruct (Ban Z) as [-> Y]. subst k.
     pose proof (PipelineEpochPrior.shared _ _ _ _ _ _ _ L I Source Tr ltac:(lia) E0) as O.
     cbn [Nat.pred] in O. congruence. }
 assert (D:p<>i).
 { intro;subst p. destruct (Ban (PipelineEpochConcurrent.busy init env s j q k i b L Q I Tr T A)) as [_ Y].
   subst k. pose proof (absent _ _ _ _ _ _ _ L I Tr ltac:(lia)). pose proof (proj1 V). congruence. }
 pose proof V as (_&[M _]&S0&_&A0&Pw).
 pose proof (sent _ _ _ _ q u p L Q ltac:(lia) S0) as F.
 assert (R:(u<k)%nat).
 { destruct (Nat.lt_ge_cases u k) as [Y|Y];[assumption|].
   destruct (Nat.eq_dec k u) as [<-|Z].
   - exfalso;apply D. exact (PipelineWriteContest.one _ _ _ _ L N p i q k ltac:(lia) S0 C).
   - rewrite (proj2 (W (Nat.pred u) ltac:(lia))) in F. discriminate. }
 pose proof (constant _ _ _ _ q k (S b) L Q ltac:(lia) W) as Y.
 assert (O:age s q u=age s q k) by (rewrite <-Y;exact A0).
 exists p,u. split;[lia|]. split;[exact A|]. split;[exact V|]. split;[exact O|].
 exact (gap _ _ _ _ q u k L N Q ltac:(lia) ltac:(intros;apply Pw;lia) O F
  (sent _ _ _ _ q k i L Q ltac:(lia) C)).
Qed.
End PipelineEpochThird.
