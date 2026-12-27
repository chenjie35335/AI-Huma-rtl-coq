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

From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPriority.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutCsrIrq HumaDutStqTrace.

Import StqWrite.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutMemStep HumaDutStqHistory HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBDFinal HumaDutLoadFetch HumaDutFetchLine
 HumaDutSequential HumaDutMatchSource HumaDutStoreSingle HumaDutReadTrace HumaDutRs2
 HumaDutStoreDecodeData HumaDutCsrEvent HumaDutUpstream HumaDutChecker HumaDutMemStep HumaDutCsrIrq
 HumaDutNoWrite HumaDutCapture0.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBHeldReplay.
From Huma Require Import HumaDutStqFastTypeQBHeldReplay.
Module StqFastTypeQBHeldChecker.

Import StqProtocol StqFastTypeQBHeldReplay.
Theorem field start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) old i -> LdEnable.trap old=false ->
 PhysicalChecker.matching old st i ->
 (fires st i=true -> data env s j i (Sequential.fetch env s j i)) ->
 StoreSingle.field env s j i 23.
Proof.
 intros L N F old st i E T M K.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 change (fires st i=true -> StqHistory.replayed s j (StqTrace.qid old i) 2 32 StqWrite.data_in mod 2^(bits (raw_key st i))=
  StoreDecodeData.rs2 st mod 2^(bits (raw_key st i))).
 intro A. specialize (K A). pose proof A as On. unfold fires in A. rewrite !andb_true_iff in A.
 assert (X:LoadFetch.raw st i=Sequential.fetch env s j i).
 { unfold st. rewrite (FetchLine.previous _ _ _ _ i L I),(Sequential.instruction _ _ _ _ i O I). reflexivity. }
 assert (D:MatchReplay.dispatched s j i=Sequential.fetch env s j i)
  by exact (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror (proj1 (proj1 A)))).
 assert (S0:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true).
 { rewrite D,<- X. exact (proj2 (proj1 A)). }
 assert (Y:NoWrite.insn old i=Sequential.fetch env s j i).
 { unfold old. exact (eq_trans (M (or_intror (proj1 (proj1 A)))) (Sequential.instruction _ _ _ _ i O I)). }
 assert (Ref:StoreDecodeData.rs2 st=MemStep.operand st i (Sequential.fetch env s j i)).
 { assert (R:ReadTrace.matching st i).
   { intros _ B0. unfold st,i in *. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
       (FetchLine.previous _ _ _ _ _ L I). exact (M (or_intror B0)). }
   rewrite <- Y. exact (eq_trans (Rs2.on_trace _ _ _ _ L Act R
      (eq_trans (proj1 (StqProtocol.fetch _ _ _ _ L Act)) On)) (MemStep.source_value _ _ _ _ L)). }
 unfold raw_key. rewrite X,Ref. exact (StqFastTypeQBHeldReplay.replay _ _ _ _ _ _ L E N F T S0 D K).
Qed.
Theorem checker23 start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 (Priority.event (env j) (env(S j)) old i ->
    CsrIrq.arbitration old st /\ PhysicalChecker.matching old st i /\
    (fires st i=true -> data env s j i (Sequential.fetch env s j i))) ->
 PhysicalEvent.passes st 23.
Proof.
 intros L N F old st i K. refine (StoreSingle.on_trace _ _ _ _ 23%nat L ltac:(cbn;auto) _).
 intro E. destruct (K E) as [C [M U]].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 pose proof (Upstream.store_fire _ _ _ _ L A C) as B.
 fold old st i in B.
 destruct (LdEnable.trap old) eqn:T.
 - change (fires st i=true -> StqHistory.replayed s j (StqTrace.qid old i) 2 32 StqWrite.data_in mod 2^(bits (raw_key st i))=
   StoreDecodeData.rs2 st mod 2^(bits (raw_key st i))).
   rewrite B,andb_false_r. discriminate.
 - exact (field _ _ _ _ L N F E T M U).
Qed.
End StqFastTypeQBHeldChecker.
