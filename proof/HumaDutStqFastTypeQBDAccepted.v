From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBStdBus.

Module B165 := StqFastTypeQBStdBus.

From Huma Require Import HumaDutPclenFifoBus.

From Huma Require Import HumaDutStqFastTypeQBDRow HumaDutStqDataStage HumaDutStqDataSelect
 HumaDutStqDataIssue HumaDutStq.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqWrite HumaDutStqUpdate.
Module StqFastTypeQBDAccepted.
Import StqDataStage StqFastTypeQBDHistory.
Definition test p:=VExprBinOp VBinShr (RV.lit 32 32)
  (VExprBinOp VBinMul (StqUpdate.slice (uop (StqDataSelect.lane p)) 165 0 5) (RV.lit 32 1)).
Definition cert p u v :=
 Stq.at_pin (uop (StqDataSelect.lane p)) 165 /\ Stq.at_pin u 1 /\
 Stq.drives v 1 (test p) /\
 Stq.drives (advance (StqDataSelect.lane p)) 1 (VExprBinOp VBinLAnd (Stq.ref u) (Stq.ref v)).
Lemma pins p : StqDataIssue.supported p -> exists u v,cert p u v.
Proof.
 intros [<- | [<- | [<- | []]]].
 - exists (Stq.Pin 53088 508 316),(Stq.Pin 53089 250 191). vm_compute;repeat constructor.
 - exists (Stq.Pin 53109 508 350),(Stq.Pin 53110 269 548). vm_compute;repeat constructor.
 - exists (Stq.Pin 53130 508 383),(Stq.Pin 53131 287 82). vm_compute;repeat constructor.

Qed.
Lemma mask x : 0<=x<32 ->
 forall d st p, ev d st (StqUpdate.slice (uop (StqDataSelect.lane p)) 165 0 5)=value 5 x ->
 ev d st (RV.resize 1 (test p))=value 1 (Z.b2z (x=?5)).
Proof.
 intros X d st p E.
 unfold ev,test,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
 assert (A:In (Z.to_nat x) (seq 0 32)) by (apply in_seq;lia).
 replace x with (Z.of_nat (Z.to_nat x)) by lia.
 generalize (Z.to_nat x) A. intros i I.
 do 32 (destruct i as [|i];[reflexivity|]). apply in_seq in I. lia.
Qed.
Lemma active d st p : observed d st -> StqDataIssue.supported p -> StqWrite.flag_of st (advance (StqDataSelect.lane p))=true ->
 Z.testbit (word st (Stq.id (uop (StqDataSelect.lane p)))) 2=true.
Proof.
 intros H P V. destruct (pins _ P) as (u&v&A&B&C&D).
 destruct (StqWrite.fragment _ _ H _ 165 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A) as [X Y].
 assert (M:PhysicalGuard.read d st (Stq.id v) (StqWrite.grab st (uop (StqDataSelect.lane p)) 0 5=?5)).
 { apply (compute _ _ H _ _ _ _ _ _ C). exact (mask _ X _ _ _ Y). }
 unfold StqWrite.flag_of in V.
 rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H _ B) M)),
   andb_true_iff,Z.eqb_eq in V.
 pose proof (PclenFifoBus.cut (word st (Stq.id (uop (StqDataSelect.lane p)))) 0 5 2 ltac:(lia) ltac:(lia)) as T.
 unfold StqWrite.grab in V. rewrite (proj2 V) in T. exact (eq_sym T).
Qed.
Theorem exists_route start env s j p :
 DutTrace.legal start env s j -> (0<j)%nat -> StqDataIssue.supported p -> StqWrite.flag_of (fst (s j)) (advance (StqDataSelect.lane p))=true ->
 exists t k,routed env s j p t k.
Proof.
 intros L J P V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (origin _ _ _ _ _ StqFastTypeQBDRow.Kind 2 L J P ltac:(cbn;lia))
    (active _ _ _ H P V)) as (t&k&X&_). exists t,k. exact X.
Qed.
End StqFastTypeQBDAccepted.
