From Huma Require Import HumaNative.
From Huma Require Import HumaDutPack.
Import Pack.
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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStore HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqStaDeferred HumaDutReadRoute HumaDutSelect HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbRetry HumaDutNpcDeepStaTlbGuard HumaDutMemReadyStore.
From Huma Require Import HumaDutPipelineStaChoice HumaDutLdOwnerClass HumaDutGuard HumaDutLoadCore HumaDutStqUpdate.
Module PipelineStaRank.
Import StqStaRequest StqFastTypeQBChoice StqFastTypeQBPort PipelineStaChoice NativeStore Select.
Definition index i:=match i with 1=>Pin 96016 501 565 | 2=>Pin 96017 502 298 | _=>Pin 96018 502 857 end.
Definition eqp b i:=match i with 1=>f1 b | 2=>f2 b | _=>
 if low (path b) then Pin 96025 503 763 else if id(f1 b)=?96027 then Pin 96032 503 764 else Pin 96039 503 765 end.
Definition gate b i:=match i with 1=>branch1 (path b) | 2=>branch2 (path b) | _=>defer (path b) end.
Definition before i:=if i=?3 then node 96038 else StqUpdate.slice valid 3 i 1.
Definition wiring l i:=let b:=path_at l in
 at_pin (index i) 3 /\ drives (eqp b i) 1 (match l with O=>VExprUniOp VUniNot (ref (index i))
 | S _=>VExprBinOp VBinEq (ref (index i)) (RV.lit 3 (Z.of_nat l)) end) /\
 drives (gate b i) 1 (VExprBinOp VBinLAnd (before i) (ref (eqp b i))).
Lemma cert l i : (l<3)%nat -> 1<=i<=3 -> wiring l i.
Proof.
 intros L I. assert (E:i=1 \/ i=2 \/ i=3) by lia. destruct E as [->|[->| ->]];do 3 (destruct l;[vm_compute;repeat split|]);lia.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma compare a x j q :
  drives q 1 (match j with O=>VExprUniOp VUniNot a
                       | S _=>VExprBinOp VBinEq a (RV.lit 3 (Z.of_nat j)) end) ->
 (j<7)%nat -> good d st 3 a x -> PhysicalGuard.read d st (id q) (x=?Z.of_nat j).
Proof.
 intros T J [X E]. apply (compute _ _ H _ _ _ _ _ _ T).
 destruct j;unfold ev,RV.resize,RV.cast;cbn [evalExpr sfbits];unfold ev in E;rewrite E.
 - change (value 1 (Z.land ((Z.b2z ((x mod 2^3) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (x =? 0); reflexivity.
 - set (c:=Z.of_nat (S j)).
   change (value 1 (Z.land ((Z.b2z ((x mod 2^3) =? (c mod 2^3)) mod 2) mod 2) 1) = value 1 (Z.b2z (x =? c))).
   rewrite (Z.mod_small _ _ X), (Z.mod_small c (2^3) ltac:(unfold c;lia)). destruct (x =? c); reflexivity.
Qed.
Lemma rank l i : (l<3)%nat -> 1<=i<=3 -> flag_of st (gate (path_at l) i)=true ->
 word st (id (index i))=Z.of_nat l.
Proof.
 intros L I E. destruct (cert l i L I) as (A&B&C).
 pose proof (compare _ _ l _ B ltac:(lia) (full _ _ H _ 3 ltac:(lia) A)) as W.
 assert (P:exists b,ev d st (before i)=value 1 (Z.b2z b)).
 { unfold before. destruct (Z.eqb_spec i 3).
   - exists (LoadLogic.flag st 96038). exact (LoadLogic.tap_bit d st H 96038 505 479 ltac:(vm_compute;auto)).
   - exists (StqFastTypeQBChoice.selected st i). exact (proj2 (StqFastTypeQBChoice.read _ _ H i ltac:(lia))). }
 destruct P as [b T].
 unfold flag_of in E. rewrite (ReadRoute.bit_value _ _ _ _ (LdOwnerClass.both _ _ H _ _ _ b _ C T W)) in E.
 exact (proj1 (Z.eqb_eq _ _) (proj2 (proj1 (andb_true_iff _ _) E))).
Qed.
Lemma unique l m i : (l<3)%nat -> (m<3)%nat -> 0<=i<3 ->
 test st (path_at l) i=true -> test st (path_at m) i=true -> l=m.
Proof.
 intros L M I X Y. assert (E:i=0 \/ i=1 \/ i=2) by lia.
 destruct E as [->|[->| ->]].
 - destruct l as [|[|[|l]]],m as [|[|[|m]]];try lia;discriminate.
 - pose proof (rank l 1 L ltac:(lia) X). pose proof (rank m 1 M ltac:(lia) Y). lia.
 - pose proof (rank l 2 L ltac:(lia) X). pose proof (rank m 2 M ltac:(lia) Y). lia.
Qed.
End Logic.
End PipelineStaRank.
