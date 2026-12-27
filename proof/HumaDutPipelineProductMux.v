From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutGprOpSelect.
Module PipelineProductMux.
Import GprOpSelect.
Section Circuit.
Variable isdiv:bool.
Let ty0:=if isdiv then 17 else 16.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma cmp p l c : atwidth (ty p) 5 -> word st (id (ty p))=ty0 ->
 eq3 p l c -> 0<=c<32 -> B (id l) (ty0=?c).
Proof.
 intros W Y D V. pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as R. rewrite Y in R.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
 assert (Bound:0<=ty0<32) by (unfold ty0;destruct isdiv;lia).
 change (value 1 (Z.land ((Z.b2z (ty0 mod 32 =? c mod 32) mod 2) mod 2) 1)=value 1 (Z.b2z (ty0=?c))).
 rewrite (Z.mod_small _ _ V),(Z.mod_small _ _ Bound). destruct (ty0=?c);reflexivity.
Qed.
Lemma empty p : verified p -> word st (id (ty p))=ty0 ->
 ev d st (choice p)=value 12 (if isdiv then 1024 else 2048).
Proof.
 intros (W & _ & _ & D0 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11) X.
 pose proof (cmp _ _ _ W X D0 ltac:(lia)) as A0.
 pose proof (cmp _ _ _ W X D1 ltac:(lia)) as A1.
 pose proof (cmp _ _ _ W X D2 ltac:(lia)) as A2.
 pose proof (cmp _ _ _ W X D3 ltac:(lia)) as A3.
 pose proof (cmp _ _ _ W X D4 ltac:(lia)) as A4.
 pose proof (cmp _ _ _ W X D5 ltac:(lia)) as A5.
 pose proof (cmp _ _ _ W X D6 ltac:(lia)) as A6.
 pose proof (cmp _ _ _ W X D7 ltac:(lia)) as A7.
 pose proof (cmp _ _ _ W X D8 ltac:(lia)) as A8.
 pose proof (cmp _ _ _ W X D9 ltac:(lia)) as A9.
 pose proof (cmp _ _ _ W X D10 ltac:(lia)) as A10.
 pose proof (cmp _ _ _ W X D11 ltac:(lia)) as A11.
 unfold ev,choice,join,op,node,RV.cast. cbn [evalExpr sfbits].
 unfold PhysicalGuard.read in *. rewrite A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11. unfold ty0. destruct isdiv;reflexivity.
Qed.
Lemma select p : routed d st -> verified p -> word st (id (ty p))=ty0 ->
 word st (id (result p))=(if isdiv then 15 else 14).
Proof.
 intros I T Y. pose proof (empty _ T Y) as Q. destruct T as (_ & A & D & _).
 destruct (I _ _ _ A) as [v V].
 assert (V1:0<=(if isdiv then 15 else 14)<2^5) by (destruct isdiv;lia). refine (MatchFtqBus.same d st _ _ _ (conj V1 _)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,tree,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in Q. unfold rd in V. rewrite Q,V. destruct isdiv;reflexivity.
Qed.
End Circuit.
End PipelineProductMux.
