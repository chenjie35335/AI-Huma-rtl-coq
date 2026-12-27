From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeScPrefix.

From Huma Require Import HumaDutNpcDeepLdState HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqEmpty.

From Huma Require Import HumaDutNpcDeepLdIqStock HumaDutNpcDeepLdIqFreePrefix
 HumaDutNpcDeepLdIqFreeMask HumaDutReadRoute.

Module PipelineWriteFirst.
Import NpcDeepLdIqEmpty NpcDeepLdIqStock StqFastTypeScPrefix NpcDeepLdIqFreeMask NpcDeepLdIqFreePrefix.
Section Trace.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vacant q:0<=q<64 -> NpcDeepLdState.busy st q=false -> Z.testbit (pool st) q=true.
Proof.
 intro Q. rewrite (pick _ _ H q Q). set (n:=Z.to_nat q).
 destruct (pins n ltac:(unfold n;lia)) as (A&B&D). unfold n in A. rewrite Z2Nat.id in A by lia. fold n in A.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [X V].
 assert (R:PhysicalGuard.read d st (id (r n)) (word st (id (pin n))=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold rd in V. rewrite V. set (x:=word st (id (pin n))) in *.
   change (0<=x<16) in X. replace x with (Z.of_nat (Z.to_nat x)) by lia.
   assert (I:(Z.to_nat x<16)%nat) by lia. revert I. generalize (Z.to_nat x). intros i J. do 16 (destruct i;[reflexivity|]);lia. }
 rewrite (ReadRoute.bit_value _ _ _ _ R),A. unfold NpcDeepLdState.busy. apply negb_false_iff.
Qed.

Lemma minimum i r q:(i<8)%nat -> 0<=r<q -> q<64 -> chosen i st q=true ->
 Z.testbit (request st i) r=false.
Proof.
 intros I R Q C. rewrite (picked _ _ H i q I ltac:(lia)) in C.
 unfold single in C. rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.lnot_spec in C by lia.
 apply andb_prop in C as [_ B]. apply negb_true_iff in B.
 destruct (Z.testbit (request st i) r) eqn:X;[|reflexivity].
 assert (Y:Z.testbit (word st (id (pre i))) (q-1)=true).
 { apply (proj2 (prefix _ _ H _ I (q-1) ltac:(lia))). exists r. repeat split;auto;lia. }
 rewrite (proj2 (StqFastTypeScPrefix.shifted (word st (id (pre i))) q 1 ltac:(lia) ltac:(lia)) (conj (ltac:(lia):1<=q) Y)) in B. discriminate B.
Qed.
Local Opaque pool.
Lemma start : request st O=pool st.
Proof. reflexivity. Qed.
Lemma prior i r:(i<8)%nat -> 0<=r<64 -> NpcDeepLdState.busy st r=false ->
 Z.testbit (request st i) r=false -> exists j,(j<i)%nat /\ chosen j st r=true.
Proof.
 intros I R B. induction i as [|i IH];intro X.
 - rewrite start,(vacant r R B) in X. discriminate.
 - rewrite (next _ _ H i r ltac:(lia) R) in X. destruct (chosen i st r) eqn:C.
   + exists i;auto.
   + rewrite andb_true_r in X. destruct (IH ltac:(lia) X) as (j&J&V). exists j;split;[lia|exact V].
Qed.
Lemma single i r q:(i<8)%nat -> 0<=r<64 -> 0<=q<64 -> chosen i st r=true -> chosen i st q=true -> r=q.
Proof.
 intros I R Q A B. destruct (Z.lt_trichotomy r q) as [X|[X|X]];[|assumption|].
 - pose proof (minimum i r q I ltac:(lia) ltac:(lia) B) as D.
   rewrite (picked _ _ H _ _ I R) in A. unfold single in A.
   rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.mod_pow2_bits_low,D in A by lia. discriminate.
 - pose proof (minimum i q r I ltac:(lia) ltac:(lia) A) as D.
   rewrite (picked _ _ H _ _ I Q) in B. unfold single in B.
   rewrite Z.mod_pow2_bits_low,Z.land_spec,Z.mod_pow2_bits_low,D in B by lia. discriminate.
Qed.
End Trace.
End PipelineWriteFirst.
