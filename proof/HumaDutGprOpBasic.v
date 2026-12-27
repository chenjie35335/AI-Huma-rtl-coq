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
Module GprOpBasic.
Import GprOpSelect.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma cmp p l c k : atwidth (ty p) 5 -> word st (id (ty p))=k ->
 eq3 p l c -> 0<=c<32 -> 0<=k<=3 -> c<>k -> B (id l) false.
Proof.
 intros W Y D V Range K. pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ W)) as R. rewrite Y in R.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
 change (value 1 (Z.land ((Z.b2z (k mod 32 =? c mod 32) mod 2) mod 2) 1)=value 1 0).
 rewrite (Z.mod_small k 32 ltac:(lia)),(Z.mod_small _ _ V),(proj2 (Z.eqb_neq k c) ltac:(lia)). reflexivity.
Qed.
Lemma empty p k : 0<=k<=3 -> verified p -> word st (id (ty p))=k ->
 ev d st (choice p)=value 12 0.
Proof.
 intros Range (W & _ & _ & D0 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11) X.
 pose proof (cmp _ _ _ _ W X D0 ltac:(lia) Range ltac:(lia)) as A0.
 pose proof (cmp _ _ _ _ W X D1 ltac:(lia) Range ltac:(lia)) as A1.
 pose proof (cmp _ _ _ _ W X D2 ltac:(lia) Range ltac:(lia)) as A2.
 pose proof (cmp _ _ _ _ W X D3 ltac:(lia) Range ltac:(lia)) as A3.
 pose proof (cmp _ _ _ _ W X D4 ltac:(lia) Range ltac:(lia)) as A4.
 pose proof (cmp _ _ _ _ W X D5 ltac:(lia) Range ltac:(lia)) as A5.
 pose proof (cmp _ _ _ _ W X D6 ltac:(lia) Range ltac:(lia)) as A6.
 pose proof (cmp _ _ _ _ W X D7 ltac:(lia) Range ltac:(lia)) as A7.
 pose proof (cmp _ _ _ _ W X D8 ltac:(lia) Range ltac:(lia)) as A8.
 pose proof (cmp _ _ _ _ W X D9 ltac:(lia) Range ltac:(lia)) as A9.
 pose proof (cmp _ _ _ _ W X D10 ltac:(lia) Range ltac:(lia)) as A10.
 pose proof (cmp _ _ _ _ W X D11 ltac:(lia) Range ltac:(lia)) as A11.
 unfold ev,choice,join,op,node,RV.cast. cbn [evalExpr sfbits].
 unfold PhysicalGuard.read in *. now rewrite A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11.
Qed.
Lemma basic p k : 0<=k<=3 -> routed d st -> verified p -> word st (id (ty p))=k ->
 word st (id (result p))=1.
Proof.
 intros Range I T Y. pose proof (empty _ _ Range T Y) as Q. destruct T as (_ & A & D & _).
 destruct (I _ _ _ A) as [v V].
 assert (V1:0<=1<2^5) by lia. refine (MatchFtqBus.same d st _ _ _ (conj V1 _)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,tree,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
 unfold ev in Q. unfold rd in V. rewrite Q,V. reflexivity.
Qed.
Lemma select p : routed d st -> verified p -> word st (id (ty p))=3 ->
 word st (id (result p))=1.
Proof. exact (basic p 3 ltac:(lia)). Qed.
End Circuit.
End GprOpBasic.
