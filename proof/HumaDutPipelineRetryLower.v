From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutShiftCheck HumaDutExLoadResponse HumaDutStqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteValid HumaDutPipelineWriteFeedback.
Import PipelineWriteValid StqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineRetryPins HumaDutPipelineRetryCompare.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback PipelineRetryEntry.
From Huma Require Import HumaDutPipelineRetryRoute.

Module PipelineRetryLower.
Definition ready_key st i:=flag st (id (key i))=false.
Definition loses st i n:=(n<6)%nat /\ (14<=other i n<i)%nat /\
 flag st (id (block (at_ i n)))=true /\ flag st (id (test (at_ i n)))=true /\ ready_key st (other i n).
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma interferes i n:(14<=i<18)%nat -> (n<6)%nat -> ready_key st i ->
 flag st (id (block (at_ i n)))=true -> loses st i n.
Proof.
 intros I N V L. unfold ready_key in V. pose proof (PipelineRetryCompare.verified _ _ I N) as F. unfold checks in F. cbv zeta in F.
 rewrite !andb_true_iff in F. destruct F as [[[[[[A B] T] D] G] X] Y].
 apply ShiftCheck.width_ok in A,B,T. apply ShiftCheck.drive_ok in G,X.
 assert (S:side i=false) by (unfold side;rewrite (proj2 (Nat.ltb_lt _ _) (proj2 I));reflexivity).
 pose proof (PipelineRetryCompare.compared _ _ H _ _ _ _ _ _ X B A S V (or_introl eq_refl)) as LT.
 destruct (Nat.ltb (other i n) i) eqn:U.
 2:{ apply Z.eqb_eq in Y. assert (W:PhysicalGuard.read d st (id (cmp (at_ i n))) false).
     { rewrite Y. pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ X)) as P. now rewrite LT in P. }
     rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ T) W)),andb_false_r in L. discriminate. }
 apply Nat.ltb_lt in U. apply andb_prop in Y as [Z0 K]. apply ShiftCheck.drive_ok in Z0,K.
 assert (Z1:(14<=other i n<i)%nat) by (unfold other in *;destruct (Nat.ltb (n+14) i);lia).
 destruct (high _ _ H _ _ _ G T (width_of _ _ _ K) L) as [T0 C].
 split;[exact N|]. split;[exact Z1|]. split;[exact L|]. split;[exact T0|].
 unfold ready_key. destruct (flag st (id (key (other i n)))) eqn:W;[|reflexivity].
 pose proof (PipelineRetryCompare.compared _ _ H _ _ _ _ _ _ Z0 B A S V (or_intror (conj eq_refl W))) as EQ.
 destruct (split_or _ _ H _ _ _ K (width_of _ _ _ X) (width_of _ _ _ Z0) C);congruence.
Qed.
Lemma lost i n:(14<=i<18)%nat -> (n<6)%nat -> ready_key st i ->
 flag st (id (sel (at_ i n)))=false -> exists l,loses st i l.
Proof.
 intro I. induction n as [|n IH];intros N F Y.
 - destruct (PipelineRetryCompare.mux _ _ I N) as [D V].
   unfold flag in Y. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 1 ltac:(lia) D
      (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) in Y.
   destruct (flag st (id (block (at_ i 0)))) eqn:L;[exists O;exact (interferes _ _ I N F L)|discriminate Y].
 - destruct (PipelineRetryCompare.mux _ _ I N) as [D V].
   unfold flag in Y. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) D
      (tap_bit _ _ H _ _ _ V) ltac:(split;[lia|reflexivity])
      (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (PipelineRetryCompare.mux i n I ltac:(lia)))))) in Y.
   destruct (flag st (id (block (at_ i (S n))))) eqn:L;
    [exists (S n);exact (interferes _ _ I N F L)|exact (IH ltac:(lia) F Y)].
Qed.
Lemma actual i:(14<=i<18)%nat -> ready_key st i -> pending st i=true.
Proof.
 intros I R. unfold ready_key in R.
 destruct (PipelineRetryRoute.selection _ _ H _ I) as (_&_&K&_).
 rewrite K in R. apply negb_false_iff in R.
 unfold PipelineRetryRoute.new_,PipelineRetryRoute.old in R.
 unfold pending. destruct (waiting st i),(issue st i);try reflexivity.
 rewrite !andb_false_r in R. discriminate R.
Qed.
Lemma cause i:(14<=i<18)%nat -> fresh st i=false ->
 flag st (id (request (wires i)))=true -> flag st (id (grant (lane i)))=false ->
 ready_key st i /\ (flag st (id (hazard (lane i)))=true \/ exists n,loses st i n).
Proof.
 intros I NF Req Loss. destruct (PipelineRetryRoute.selection _ _ H _ I) as (_&_&T&E).
 assert (Y:ready_key st i).
 { unfold ready_key. rewrite T. rewrite E,NF in Req. cbn [orb] in Req. now rewrite Req. }
 split;[exact Y|].
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&A&D&K&C&U&_).
 destruct (PipelineWriteFeedback.verify _ I) as (_&R&_).
 pose proof (logical _ _ H _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_of _ _ _ R))
    (ArbKill.invert _ _ H _ _ _ _ _ K (tap_bit _ _ H _ _ _ (width_of _ _ _ D)))) as S.
 pose proof (PipelineRetryCompare.mux i 5 I ltac:(lia)) as [X _].
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ U S (tap_bit _ _ H _ _ _ (width_of _ _ _ X)))),Req in Loss.
 destruct (flag st (id (hazard (lane i)))) eqn:J;[left;reflexivity|right].
 exact (lost i 5 I ltac:(lia) Y Loss).
Qed.
End View.
End PipelineRetryLower.
