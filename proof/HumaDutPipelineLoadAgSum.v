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
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Unique.

From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaAccept
 HumaDutPipelineLoadPaForward HumaDutInput HumaDutPipelineAgUnique HumaDutStqFastTypeQPlain.
From Huma Require Import HumaNative.
From Huma Require Import HumaDutPc HumaDutStore HumaDutExLoadAgPath HumaDutExLoadAgSelect HumaDutExLoadAgUpdate HumaDutExLoadAgFinal HumaDutPipelineAgSeen.
Module PipelineLoadAgSum.
Import PipelineL1Unique PipelineLoadPaForward ExLoadAgPath ExLoadAgUpdate ExLoadAgSelect NativeStore.
Definition base i:=236320+29*Z.of_nat i.
Definition offs i:=236310+29*Z.of_nat i.
Definition code i:=236308+29*Z.of_nat i.
Definition plus st i:=(word st (base i)+word st (offs i)) mod 2^32.
Definition out i:=L (PipelineLoadPaSource.lane i) (if Nat.eqb i 3 then 8 else 7) (nth i [778;972;1166;12] 0)%nat.
Lemma adder d st i:observed d st -> (i<4)%nat -> PipelineLoadPaSource.value st i=plus st i.
Proof.
 intros H I.
 assert (M:located 849 (348+29*i)%nat (base i) 32 /\ located 849 (338+29*i)%nat (offs i) 32 /\
   drives (out i) 32 (VExprBinOp VBinAdd (node (base i)) (node (offs i)))).
 { destruct i as [|[|[|[|i]]]];try lia;vm_compute;repeat constructor;discriminate. }
 destruct M as (A&B&C).
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [P R].
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [X T].
 unfold PipelineLoadPaSource.value. rewrite (proj2 (Nat.ltb_lt i 4) I).
 apply (ExLoadMux.write _ _ H (out i) 32 _ (width_of _ _ _ C)).
 apply (compute _ _ H _ _ _ _ _ _ C).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R,T. rewrite R,T.
 change (value 32 (Z.land (((word st (base i) mod 2^32 + word st (offs i) mod 2^32) mod 2^32) mod 2^32)
    (Z.ones 32)) = value 32 (plus st i)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ P) by lia. reflexivity.
Qed.
Lemma chosen d st q:observed d st -> 0<=q<64 -> accepted st q=true ->
 exists i,(i<4)%nat /\ ag st i /\ at_ag st i=q /\ funct st (selected st q)=word st (code i).
Proof.
 intros H B Ac. rewrite (PipelineLoadPaAccept.signal _ _ H _ B) in Ac.
 unfold ExLoadAgSelect.selected,ExLoadAgSelect.choose. set (u:=route q) in *.
 assert (R: forall i,(i<4)%nat -> win st (PipelineAgSeen.member i q)=true ->
   ag st i /\ at_ag st i=q) by (intros;now apply (from_hit _ _ H)).
 destruct (win st (s0 u)) eqn:X.
 { destruct (R 3%nat ltac:(lia) X). exists 3%nat. split;[lia|]. split;[assumption|]. split;[assumption|reflexivity]. }
 destruct (win st (s1 u)) eqn:Y.
 { destruct (R 2%nat ltac:(lia) Y). exists 2%nat. split;[lia|]. split;[assumption|]. split;[assumption|reflexivity]. }
 destruct (win st (s2 u)) eqn:Z.
 { destruct (R 1%nat ltac:(lia) Z). exists 1%nat. split;[lia|]. split;[assumption|]. split;[assumption|reflexivity]. }
 destruct (R 0%nat ltac:(lia) Ac). exists 0%nat. split;[lia|]. split;[assumption|]. split;[assumption|reflexivity].
Qed.
Theorem source init env s a u:
 DutTrace.legal init env s (S a) -> StqFastTypeQPlain.no_atomic s (S a) ->
 (0<a)%nat -> 0<=u<64 -> accepted (fst(s a)) u=true ->
 exists l,(l<4)%nat /\ ag (fst(s a)) l /\ at_ag (fst(s a)) l=u /\
 PipelineLoadPaAccept.va (fst(s a)) u=plus (fst(s a)) l /\
 snd(ExLoadAgFinal.source s a u)=word (fst(s a)) (code l).
Proof.
 intros L N T B A. destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H _]].
 destruct (source_of _ _ H _ B A) as (l&I&G&E&V).
 destruct (chosen _ _ _ H B A) as (j&J&Y&U&F).
 assert (l=j).
 { destruct (Nat.eq_dec l j);[assumption|]. exfalso.
   exact (PipelineAgUnique.separated _ _ _ _ L N T l j I J n G Y (eq_trans E (eq_sym U))). }
 subst j. exists l. rewrite V,(adder _ _ _ H I). repeat split;assumption.
Qed.
End PipelineLoadAgSum.
