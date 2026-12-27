From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineStoreReport.
From Huma Require Import HumaDutPipelineStorePending.
From Huma Require Import HumaDutPipelineStoreInterleave.

From Huma Require Import HumaDutPipelineWriteStall.
From Huma Require Import HumaDutPipelineEpochCost HumaDutPipelineEpochLimit
 HumaDutPipelineEpochForty HumaDutPipelineEpochBank HumaDutPipelineWriteClass
 HumaDutPipelineWriteCurrent HumaDutPipelineWriteStampPair HumaDutPipelineWriteResource
 HumaDutWbRobRetained HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep HumaDutLdOwnerRead
 HumaDutNpcDeepLdAg HumaDutNpcDeepStaTlbRetire HumaDutNpcDeepStaTlbOperand HumaDutEdge.
From Huma Require Import HumaDutPipelineEpochRound HumaDutPipelineEpochPorts
 HumaDutPipelineEpochThird HumaDutPipelineEpochRest HumaDutPipelineEpochRapid
 HumaDutPipelineEpochFive HumaDutPipelineWriteContest HumaDutPipelineStoreEpoch
 HumaDutNpcDeepStaTlbBase HumaDutPipelineWriteStampSource.
From Huma Require Import HumaDutPipelineEpochIssued HumaDutNpcDeepStaTlbRsStore.
From Huma Require Import HumaDutPipelineEpochBoot.
Module PipelineStoreRound.
Lemma separated init env s h q v k p i :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> 0<=q<64 ->
 (v<k /\ k<=h /\ 14<=p<18 /\ 14<=i<18)%nat ->
 PipelineWriteContest.claimed env s p q v -> PipelineWriteContest.claimed env s i q k ->
 (v+3<=k)%nat.
Proof.
 intros L N Q T U V.
 pose proof (PipelineEpochThird.sent _ _ _ _ q v p L Q ltac:(lia) U) as A.
 pose proof (PipelineEpochThird.sent _ _ _ _ q k i L Q ltac:(lia) V) as B.
 destruct U as [J [P _]]. destruct V as [K [R _]].
 destruct v as [|a],k as [|b];try lia. cbn [Nat.pred] in A,B,P,R.
 destruct (Nat.eq_dec b (S a)) as [->|Y].
 - pose proof (PipelineEpochFive.side _ _ _ _ _ L N Q a ltac:(lia) P R).
   pose proof (PipelineEpochRapid.issued _ _ _ A).
   pose proof (PipelineEpochRapid.issued _ _ _ B). lia.
 - destruct (Nat.eq_dec b (S(S a))) as [->|Z];[|lia].
   rewrite (PipelineEpochRest.skip _ _ _ a q
    (WbRobRetained.prefix _ _ _ _ (S(S(S a))) L ltac:(lia)) ltac:(intros x y H;apply N;lia)
    ltac:(lia) Q P A) in B. discriminate.
Qed.
Definition early s q p:=exists a b xs, NoDup xs /\ (b<p /\ 59<=p+List.length xs)%nat /\
 (forall x,In x xs -> PipelineEpochPorts.direct s q a b x).
Lemma bound init env s j q k r i l :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> 0<=q<64 ->
 PipelineWriteStampPair.ordered env s q j k r i l ->
 PipelineWriteStampSource.tracked s q j i k ->
 (52<=S(S j))%nat /\ ((59<=S(S j))%nat \/ early s q (S(S j))).
Proof.
 intros L N Q O Tr. pose proof O as ([I [_ [_ [K R]]]]&_&_&D&_).
 pose proof (PipelineEpochBoot.first _ _ _ _ q k i L N Q ltac:(lia) (proj1 (proj2 D))) as Start.
 destruct (le_dec 59 (S(S j))) as [J|J];[split;[lia|left;lia]|].
 destruct (PipelineEpochForty.interval _ _ _ _ _ _ _ _ _ L N Q O) as (z&Z0&_&Z1).
 destruct (PipelineEpochRound.required _ _ _ _ _ _ _ _ _ L N Q O Tr ltac:(lia))
 as (a&T&_&[(p&v&V&_&_&_&m&M&_&G)|[G [_ [_ H]]]]);[lia|].
 split;[lia|right]. destruct H as (xs&ps&U&_&_&[W [X Y]]&F&B).
 exists a,(Nat.pred r),xs. split;[exact U|]. split;[split;[lia|]|exact F].
 destruct ps as [|p ps];[cbn [List.length] in X;lia|].
 destruct (B p (or_introl eq_refl)) as (x&_&_&[P _]&_&_&v&V&(_&_&C&_)&_).
 pose proof (PipelineEpochBoot.first _ _ _ _ q v p L N Q ltac:(lia) C) as Earlier.
 pose proof (separated init env s (S j) q v k p i L N Q ltac:(lia) C (proj1 (proj2 D))). lia.
Qed.
Definition clear env (s:nat->IFF) p n:=forall j q,p=S(S j) -> 0<=q<64 ->
 NpcDeepLdAg.sent (fst(s p)) q=true -> LdOwnerRead.index (fst(s p)) q=Z.of_nat n ->
 NpcDeepLdKeep.state (fst(s p)) q=9 ->
 PipelineWriteResource.exposure env s q (S j) -> PipelineWriteStall.schedule env s q (S j) ->
 (exists i l,PipelineWriteClass.mixed (fst(s(S j))) q i l) \/ (PipelineEpochIssued.confirmed env s q j /\
 (52<=p)%nat /\ ((59<=p)%nat \/ early s q p)) -> False.
Lemma refine_write init env s h p n:DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h ->
 (p<=h)%nat -> clear env s p n -> PipelineWriteStall.clear env s p n.
Proof.
 intros L N T C j q J Q V I B O R. apply (C j q J Q V I B O R).
 destruct (PipelineWriteClass.choose (fst(s(S j))) q) as [Y|Y];[left;exact Y|right].
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as P.
 assert (NA:StqFastTypeQPlain.no_atomic s (S j)) by (intros a b X;apply N;lia).
 subst p. pose proof (PipelineWriteCurrent.uniform _ _ _ _ _
   (WbRobRetained.prefix _ _ _ _ (S(S j)) L T) Q B Y) as A.
 destruct O as (k0&r0&i0&l0&t&u&_&_&_&_&_&_&_&_&_&D).
 pose proof (PipelineEpochIssued.from_banks _ _ _ _ _ P NA Q D A) as H.
 split;[exact H|]. destruct H as (k&r&i&l&W&X&_).
 exact (bound _ _ _ _ _ _ _ _ _ P NA Q W X).
Qed.
Definition inputs env:=PipelineStoreInterleave.needs (clear env) env.
Section Store.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem priority :
 (PipelineStoreReport.safe env s j -> NpcDeepStaTlbRsStore.inputs env s j i) ->
 (PipelineStoreReport.safe env s j -> bitSlice x 20 25<>0 -> inputs env s j i x) ->
 (PipelineStoreReport.ports s j /\ PipelineStoreReport.lanes env s j <-> PipelineStoreReport.safe env s j).
Proof.
 intros R T. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as A.
 apply (PipelineStorePending.priority _ _ _ _ L N E F I K).
 - intros G. refine (NpcDeepStaTlbRetire.address _ _ _ _ L K E F I ltac:(intros a b Y;apply N;lia) G _).
   exact (NpcDeepStaTlbOperand.reduce _ _ _ _ _ (DutEdge.previous _ _ _ _ L) ltac:(intros a b Y;apply A;lia) (NpcDeepStaTlbBase.reduce _ _ _ _ L E F I K ltac:(intros a b Y;apply N;lia) G
     (NpcDeepStaTlbRsStore.reduce _ _ _ _ L E F I K ltac:(intros a b Y;apply N;lia) G (R G)))).
 - intros G B. refine (PipelineStoreInterleave.weaken env s j _ _ (T G B)).
   intros p n P W. exact (PipelineWriteStall.sufficient _ _ _ _ _ _ L A P (refine_write _ _ _ _ _ _ L A P W)).
Qed.
End Store.
End PipelineStoreRound.
