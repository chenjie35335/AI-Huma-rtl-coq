From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutGuard HumaDutReadRoute HumaDutPipelineWriteFeedback.
Import HumaNative.

From Huma Require Import HumaDutPipelineRetryPins.

Module NpcDeepLdIqS2Bank.
Import PipelineRetryPins PipelineWriteFeedback.
Definition field i:=t (nth (i-14)%nat [p 177577 804 280;p 177592 804 357;p 177606 804 360;p 177622 811 422] (p 0 0 0)) 32 6.
Definition bank st i:=pick st 4 (field i).
Definition probe i n:=nth n (nth (i-14)%nat
 [[p 177717 804 389;p 177721 804 401;p 177725 812 375];
  [p 177748 804 390;p 177755 804 402;p 177759 812 376];
  [p 177782 804 403;p 177789 804 404;p 177795 812 377];
  [p 177819 812 378;p 177827 812 379;p 177833 812 380]] []) (p 0 0 0).
Lemma wires_ok i n:(14<=i<18)%nat -> (n<3)%nat ->
 let j:=other i n in proper 4 (field i) /\ proper 4 (field j) /\
 drives (probe i n) 1 (VExprBinOp VBinEq (tap_expr 4 (field j)) (tap_expr 4 (field i))) /\
 drives (test (at_ i n)) 1 (la (op (request (wires j))) (op (probe i n))).
Proof.
 intros I N. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 destruct n as [|[|[|n]]];try lia;vm_compute;repeat constructor;discriminate.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Definition lit_ i:=flag st (id (key i)).
Lemma compare a i j op':(14<=i<18)%nat -> (14<=j<18)%nat -> atwidth (key i) 1 -> atwidth (key j) 1 ->
 drives a 1 (VExprBinOp op' (pri j) (pri i)) -> (op'=VBinLt \/ op'=VBinEq) ->
 flag st (id a)=(if match op' with VBinLt=>true|_=>false end then negb (lit_ j) && lit_ i else Bool.eqb (lit_ j) (lit_ i)).
Proof.
 intros I J A B D T. apply (ReadRoute.bit_value d st _ _). apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 pose proof (tap_bit _ _ H _ _ _ A) as U. pose proof (tap_bit _ _ H _ _ _ B) as V.
 unfold ev,pri,side,join,op,node,RV.resize,RV.cast,lit_. rewrite (proj2 (Nat.ltb_lt _ _) (proj2 I)),(proj2 (Nat.ltb_lt _ _) (proj2 J)).
 cbn [evalExpr sfbits]. unfold PhysicalGuard.read in U,V. rewrite U,V.
 destruct T as [->| ->];destruct (flag st (id (key j))),(flag st (id (key i)));reflexivity.
Qed.
End Run.
End NpcDeepLdIqS2Bank.
