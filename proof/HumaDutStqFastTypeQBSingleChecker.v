From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq HumaDutStqTrace.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaStore.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqStaHistory HumaDutStqStaWitness.
From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqStaHistory.

From Huma Require Import HumaDutStqFastTypeQBSingleFinal HumaDutStoreSingle HumaDutStqFastSingle
 HumaDutStqFastOutputs HumaDutStqFastCode HumaDutFetchLine HumaDutLoadFetch HumaDutCsrEvent
 HumaDutUpstream HumaDutSequential HumaDutMatchSource HumaDutMemStep HumaDutChecker HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSingleChecker.
Import StqProtocol.
Definition masks old st i :=
 let q:=StqTrace.qid old i in let op:=raw_key st i in let w:=bits op in
 let code:=StqTrace.func old q in let off:=StqTrace.pa old q mod 4 in
 code = LoadHistory.funct3 (LoadFetch.raw st i) /\ code<>3 /\
 HumaStore.width code=w /\ DutTrace.signal st 104019 6 w /\
 StqFastOutputs.mask old i=MemStep.mask op /\
 StqFastOutputs.mask old i=HumaStore.spec_mask w /\
 (HumaStore.aligned code off ->
  StqFastOutputs.full old i=StqFastOutputs.strb old i /\
  StqFastOutputs.strb old i=Z.shiftl (Z.ones (w/8)) off).
Theorem field start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) old i -> LdEnable.trap old=false ->
 PhysicalChecker.matching old st i ->
 StoreSingle.field env s j i 22 /\ (fires st i=true -> masks old st i).
Proof.
 intros L N F old st i E T M.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 assert (D:fires st i=true -> MatchReplay.dispatched s j i=LoadFetch.raw st i).
 { intro A. unfold fires in A. rewrite !andb_true_iff in A.
   pose proof (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror (proj1 (proj1 A)))) as B.
   unfold st. rewrite (FetchLine.previous _ _ _ _ i L I),(Sequential.instruction _ _ _ _ i O I). exact B. }
 assert (W:fires st i=true -> stores (raw_key st i)=true /\
    StqStaWitness.width_path env s j (StqTrace.qid old i) (LoadFetch.raw st i)).
 { intro A. specialize (D A). unfold fires in A. rewrite !andb_true_iff in A.
   split;[exact (proj2 (proj1 A))|]. rewrite <- D.
   apply (StqFastTypeQBSingleFinal.width _ _ _ _ _ L E N F T).
   rewrite D. exact (proj2 (proj1 A)). }
 split.
 - change (fires st i=true -> HumaStore.width (StqStaHistory.func env s j (StqTrace.qid old i))=bits (raw_key st i)).
   intro A. destruct (W A) as [U V]. exact (StqStaWitness.size_ok _ _ _ _ _ U V).
 - intro A. destruct (W A) as [U V].
   pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ O I)) as Q.
   destruct (StqFastCode.decoded _ _ _ _ _ _ O Q U V) as (B&_&K&X).
   destruct (StqFastOutputs.on_trace _ _ _ _ _ O I) as (Mask&_&Full&Low).
   pose proof (proj1 (proj2 (StqFastSingle.captures _ _ _ _ L))) as Size.
   fold old st i in B,K,X,Mask,Full,Low,Size. unfold raw_key in *.
   unfold masks,raw_key. cbv zeta.
   refine (conj B (conj K (conj X (conj _ _)))).
   + rewrite <- X. exact Size.
   + rewrite Mask,X. split.
     * unfold MemStep.mask,bits. destruct (8227 =? LoadHistory.key (LoadFetch.raw st i)),(4131 =? LoadHistory.key (LoadFetch.raw st i));reflexivity.
     * split.
       -- unfold bits. destruct (8227 =? LoadHistory.key (LoadFetch.raw st i)),(4131 =? LoadHistory.key (LoadFetch.raw st i));reflexivity.
       -- intro R. destruct (HumaStore.aligned_lanes _ _ R) as (Y&_&_&Z&P&_).
          rewrite Low,Full,P,<- X,Y,Z. replace (8*2^StqTrace.func old (StqTrace.qid old i)/8)
            with (2^StqTrace.func old (StqTrace.qid old i )) by (symmetry;rewrite Z.mul_comm,Z.div_mul by lia;reflexivity). auto.
Qed.
Theorem checker22 start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 (Priority.event (env j) (env(S j)) old i ->
    CsrIrq.arbitration old st /\ PhysicalChecker.matching old st i) ->
 PhysicalEvent.passes st 22.
Proof.
 intros L N F old st i K. refine (StoreSingle.on_trace _ _ _ _ 22%nat L ltac:(cbn;auto) _).
 intro E. destruct (K E) as [C M].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (Upstream.store_fire _ _ _ _ L A C) as B.
 fold old st i in B.
 destruct (LdEnable.trap old) eqn:T.
 - change (fires st i=true -> HumaStore.width (StqStaHistory.func env s j (StqTrace.qid old i))=bits (raw_key st i)).
   rewrite B,andb_false_r. discriminate.
 - exact (proj1 (field _ _ _ _ L N F E T M)).
Qed.
End StqFastTypeQBSingleChecker.
