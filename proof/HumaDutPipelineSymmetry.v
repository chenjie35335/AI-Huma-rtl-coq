From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutPriority HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutGprIqLayout.

From Huma Require Import HumaDutGprIqGrant.

From Huma Require Import HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutRobDonePhysical.
From Huma Require Import HumaDutWbRobTransition HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineIqRead.

From Huma Require Import HumaDutNpcDeepLdIqBusyWindow HumaDutNpcDeepLdIqLsuStable.
From Huma Require Import HumaDutPipelineLsuRead HumaDutSlots HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutArithmetic HumaDutAddMove HumaDutStqDataVersion.
Module PipelineSymmetry.
Import NpcDeepLdIqBusyWindow WbRob WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Section Dispatch.
Variable prior:(nat->IFF)->nat->nat->nat->nat->Prop.
Hypothesis age:forall s p n u q,prior s p n u q->(0<q<p)%nat.
Definition distinct (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in (b=true -> v<>version (fst(s k)) k i x false) -> 0<snd v<128 ->
 condition s k i x t q false (snd v) \/
 (current s k /\ NpcDeepLdIqLsuStable.stable s (S t) q (snd v) (fst v)).

Lemma same st k i x : bitSlice x 15 20=bitSlice x 20 25 ->
 version st k i x true=version st k i x false.
Proof. unfold version,StqDataVersion.rs2,AddMove.version. intros H. now rewrite H. Qed.
Lemma pair_dec (a b:nat*Z) : {a=b}+{a<>b}.
Proof. decide equality;[apply Z.eq_dec|apply Nat.eq_dec]. Defined.
Lemma expand s k i x : x mod 128=51 -> distinct s k i x ->
 PipelineLsuRead.requested prior s k i x.
Proof.
 intros O D t m A p P Cl u U En Y q Q G b v V.
 specialize (D t m A p P Cl u U En Y q Q G).
 assert (One:condition s k i x t q false (snd v) \/
    (current s k /\ NpcDeepLdIqLsuStable.stable s (S t) q (snd v) (fst v))).
 { destruct (pair_dec v (version (fst(s k)) k i x false)) as [Eq|Ne].
   - rewrite Eq in V |- *. exact (D false ltac:(discriminate) V).
   - exact (D b (fun _=>Ne) V). }
 destruct One as [[C [H|[X [T [_ R]]]]]|H];[left;exact (conj C (or_introl H))| |now right].
 left. exact (conj C (or_intror (conj X (conj T (conj (or_introl O) R))))).
Qed.
Theorem issued init env s k :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> PipelineLsuRead.requested prior s k i x -> PipelineIqRead.received prior s k i.
Proof.
 intros L i E N K x O D.
 exact (PipelineIqRead.issued prior age _ _ _ _ L E N K O
   (PipelineLsuRead.reduce prior age _ _ _ _ _ L E N (proj1 K) O
     (PipelineLsuRead.wake prior age _ _ _ _ _ _ L E N D))).
Qed.
End Dispatch.
Definition alu := issued StqFastTypeQBHeldRelay.prior (fun _ _ _ _ _ X=>proj1 X).
End PipelineSymmetry.
