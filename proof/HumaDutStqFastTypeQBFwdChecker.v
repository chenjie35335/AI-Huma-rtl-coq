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
From Huma Require Import HumaDutStqFastTypeQBFReplay.

From Huma Require Import HumaDutStqFastTypeQBFChecker HumaDutStqFastTypeQBFwdControl.
Module StqFastTypeQBFwdChecker.
Import StqProtocol StqFastTypeQBFwdControl.
Theorem checker23 start env s j :
 DutTrace.legal start env s (S j) -> StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 (Priority.event (env j) (env(S j)) old i ->
    CsrIrq.arbitration old st /\ PhysicalChecker.matching old st i /\
    (fires st i=true -> StqFastTypeQBFwdControl.inputs env s j i (Sequential.fetch env s j i))) ->
 PhysicalEvent.passes st 23.
Proof.
 intros L N F old st i Y.
 refine (StqFastTypeQBFChecker.checker23 _ _ _ _ L N F _).
 intro E. destruct (Y E) as [C [M K]]. split;[exact C|]. split;[exact M|].
 intro G. exact (reduce _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) E (proj1 (Slots.on_trace _ _ _ _ L)) (K G)).
Qed.
End StqFastTypeQBFwdChecker.
