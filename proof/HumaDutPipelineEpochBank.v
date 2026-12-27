From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute.

From Huma Require Import HumaDutPipelineRetryLatch.

From Huma Require Import HumaDutBus HumaDutPipelineRetryCause HumaDutPipelineRetryLower
 HumaDutPipelineRetryWho HumaDutPipelineRetryBank HumaDutPipelineWriteQuota HumaDutWbRobRetained
 HumaDutPipelineWriteHistory HumaDutPipelineWriteDcl HumaDutPipelineEpochInterval.
Import Bus.

From Huma Require Import HumaDutNpcDeepLdIqS2Capture HumaDutNpcDeepLdIqS2Address
 HumaDutNpcDeepLdIqS2Bank HumaDutPipelineWriteStampSource HumaDutPipelineEpochPressure.
Import PipelineEpochPressure PipelineWriteStampSource.
Module PipelineEpochBank.
Definition bank (s:nat->IFF) i k:=bitSlice (NpcDeepLdIqS2Address.physical (fst(s k)) i) 6 10.
Lemma ready d st i:observed d st -> (14<=i<18)%nat ->
 PipelineRetryLower.ready_key st i -> open_slot st i.
Proof.
 intros H I V. destruct (PipelineRetryRoute.selection _ _ H _ I) as (_&_&X&_).
 unfold PipelineRetryLower.ready_key in V. rewrite X in V.
 unfold PipelineRetryRoute.new_,PipelineRetryRoute.old,PipelineRetryRoute.open_ in V.
 unfold open_slot,no_block.
 destruct (fresh st i),(flag st (id (blocked (lane i))));try discriminate;auto.
Qed.
Lemma same init env s q j i k t :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> tracked s q j i k -> (k<=t<j)%nat ->
 PipelineRetryLower.ready_key (fst(s t)) i ->
 NpcDeepLdIqS2Bank.bank (fst(s t)) i=bank s i k.
Proof.
 intros L I W T V. pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as M.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d H].
 destruct (ready _ _ _ H I V) as [F N].
 destruct (proj2 W (S t) ltac:(lia)) as [[[A _] _]|[_ [[_ P] [E _]]]].
 - rewrite (PipelineRetryLatch.ready _ _ _ _ i M I N F) in A. discriminate.
 - rewrite (proj1 (NpcDeepLdIqS2Capture.requested _ _ _ _ _ _ M I P)) in E.
   rewrite (NpcDeepLdIqS2Address.bank _ _ I),E. reflexivity.
Qed.
Definition contention (s:nat->IFF) i k t:=
 let st:=fst(s t) in let aft:=fst(s(S t)) in
 (i=17%nat /\ PipelineWriteQuota.traffic s t) \/
 (NpcDeepLdIqS2Bank.bank st i=bank s i k /\
 ((PipelineRetryWho.hazard st aft i /\ pick st 4 PipelineRetryBank.fillrow=bank s i k) \/
 (rival st aft i /\ exists l,(14<=l<i)%nat /\ pending st l=true /\
 PipelineRetryLower.ready_key st l /\ NpcDeepLdIqS2Bank.bank st l=bank s i k))).
Lemma reason init env s q j i k t :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> tracked s q j i k -> (k<=t<j)%nat ->
 pressure s t i -> contention s i k t.
Proof.
 intros L I W T [[A|A]|A];[right|right|now left].
 - pose proof (same _ _ _ _ _ _ _ _ L I W T (proj1 (proj1 A))) as X.
   split;[assumption|left]. split;[exact A|]. exact (eq_trans (proj2 (proj2 (proj2 A))) X).
 - pose proof (same _ _ _ _ _ _ _ _ L I W T (proj1 A)) as X.
   split;[assumption|right]. split;[exact A|]. destruct A as (_&_&n&B&C).
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exists (PipelineRetryPins.other i n).
   exact (conj (proj1 (proj2 B)) (conj C (conj (proj2 (proj2 (proj2 (proj2 B))))
    (eq_trans (PipelineRetryBank.compete _ _ H i n I B) X)))).
Qed.
Definition burden (s:nat->IFF) i k j:=forall a,(k<=a /\ a+3<=j)%nat ->
 exists t,(a<=t<a+3)%nat /\ contention s i k t.
Lemma period init env s q j i k :
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> tracked s q j i k ->
 PipelineWriteDcl.returned (fst(s(S j))) q i -> PipelineWriteHistory.trail s i q k (S j) ->
 burden s i k j.
Proof.
 intros L I W E B a T.
 pose proof (PipelineEpochInterval.powered _ _ _ _ _ _ _ a L I E B ltac:(lia)) as P.
 pose proof (PipelineEpochInterval.powered _ _ _ _ _ _ _ (S a) L I E B ltac:(lia)) as R.
 assert (V:forall t,(a<=t<=S(S(S a)))%nat -> pending (fst(s t)) i=true).
 { intros t U. destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
   exact (PipelineRetryCause.occupancy _ _ H _ _ I (proj2 (proj2 B) t ltac:(lia))). }
 destruct (three _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S(S(S a))) L ltac:(lia)) I P R V) as (t&A&Y).
 exists t. split;[exact A|]. exact (reason _ _ _ _ _ _ _ t L I W ltac:(lia) Y).
Qed.
End PipelineEpochBank.
