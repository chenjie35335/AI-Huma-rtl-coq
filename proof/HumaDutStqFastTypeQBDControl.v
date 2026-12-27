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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchReplay HumaDutStqProtocol.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol.

From Huma Require Import HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBUnited.

From Huma Require Import HumaDutStqFastTypeQBDClosed.

From Huma Require Import HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeQBPayloadFault.
From Huma Require Import HumaDutStqFastTypeQBDReadAt HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBDChecker
 HumaDutStqFastTypeQBDFinal HumaDutMatchSource HumaDutChecker HumaDutCsrEvent HumaDutCsrIrq
 HumaDutSequential HumaDutStqProtocol HumaDutStqFastTypeQBPayloadFault.
Module StqFastTypeQBDControl.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBDReadAt StqProtocol.
Definition data env s j i x :=
 StqFastTypeQBPayloadFault.fault (fst(s j)) (qid s j i)=false /\
 StqFastTypeQBDClosed.prior_safe env s j i /\
 forall a b r h,span env s j i a b -> origin env s a b r h -> sources s j i a b x h.
Theorem reduce start env s j i x :
 DutTrace.legal start env s j -> (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> data env s j i x ->
 StqFastTypeQBDFinal.data env s j i x.
Proof.
 intros L I N <- [D [P U]]. apply (StqFastTypeQBDReadAt.reduce _ _ _ _ _ _ L).
 refine (conj D (conj P _)). intros a b B r h O.
 exact (conj (StqFastTypeQBDDecoded.decoded _ _ _ _ _ _ _ _ _ L I N B (proj2 O)) (U a b r h B O)).
Qed.
Theorem zero start env s j i x :
 DutTrace.legal start env s j -> (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> bitSlice x 20 25=0 ->
 StqFastTypeQBPayloadFault.fault (fst(s j)) (qid s j i)=false ->
 StqFastTypeQBDClosed.prior_safe env s j i ->
 StqFastTypeQBDFinal.data env s j i x.
Proof.
 intros L I N D Z F P. apply (reduce _ _ _ _ _ _ L I N D).
 refine (conj F (conj P _)). intros a b r h B O Y. contradiction.
Qed.
Theorem checker23 start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 (Priority.event (env j) (env(S j)) old i ->
    CsrIrq.arbitration old st /\ PhysicalChecker.matching old st i /\
    (fires st i=true -> data env s j i (Sequential.fetch env s j i))) ->
 PhysicalEvent.passes st 23.
Proof.
 intros L N F old st i K. apply (StqFastTypeQBDChecker.checker23 _ _ _ _ L N F).

 intro E. destruct (K E) as [C [M U]]. refine (conj C (conj M _)).
 intro Y. pose proof Y as A. unfold fires in A. rewrite !andb_true_iff in A.
 pose proof (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror (proj1 (proj1 A)))) as D.
 exact (reduce _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L)) N D (U Y)).
Qed.
End StqFastTypeQBDControl.
