From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineL1Bus.

From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineRpGate.
From Huma Require Import HumaDutPipelineRpMux HumaDutNpcDeepLdIqRpMask HumaDutNpcDeepLdIqRpPass
 HumaDutNpcDeepLdIqRpSelect HumaDutNpcDeepLdCuts.
Module NpcDeepLdIqRpSelo.
Import PipelineRpPins PipelineRpGate PipelineL1Bus PipelineRpMux NpcDeepLdIqRpMask.
Definition mask_mux i j := nth j (nth i [[selection O];
[(L 331995 521 648);(L 331992 523 501);(L 331988 524 545);(L 331985 526 275)];
[(L 331981 528 139);(L 331978 532 938);(L 331974 535 479);(L 331971 538 297)];
[(L 331968 539 864);(L 331964 543 55);(L 331961 563 29);(L 331958 567 129)]] []) (L 0 0 0).
Definition result i:=match i with O=>selection O|S _=>mask_mux i 3 end.
Definition masks i:=block 64 (mask_mux i) selection i 4.
Lemma cert i:(0<i<4)%nat -> PipelineL1Bus.checked (masks i).
Proof.
 intro I. assert (i=1%nat \/ i=2%nat \/ i=3%nat) as [->|[->| ->]] by lia;
  vm_compute;repeat constructor;discriminate.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma match_slot i j k: (0<i<4)%nat -> (j<k<=4)%nat -> slot st i j ->
 val st (block 64 (mask_mux i) selection i k)=word st (id (selection j)).
Proof.
 intros I K S0. induction k as [|k IH];[lia|].
 cbn [block val]. rewrite (rank _ _ H i k I ltac:(lia)),(proj2 S0).
 destruct (j=?k)%nat eqn:E.
 - apply Nat.eqb_eq in E;subst k. rewrite Z.eqb_refl;reflexivity.
 - apply Nat.eqb_neq in E. rewrite (proj2 (Z.eqb_neq (Z.of_nat j) (Z.of_nat k)) ltac:(lia)). apply IH;lia.
Qed.
Lemma word_slot i j: (i<4)%nat -> (j<4)%nat -> slot st i j ->
 word st (id (result i))=word st (id (selection j)).
Proof.
 intros I J S0. destruct i as [|i].
 - destruct S0 as [_ K]. change (0=Z.of_nat j) in K. replace j with O by lia. reflexivity.
 - pose proof (cert (S i) ltac:(lia)) as A. unfold masks in A; cbn [block] in A.
   transitivity (val st (masks (S i))).
   + exact (value_at _ _ _ _ _ _ H A).
   + exact (match_slot (S i) j 4 ltac:(lia) ltac:(lia) S0).
Qed.
Lemma chosen_mask i:(i<4)%nat -> flag st (id (taken i))=true ->
 let q:=word st (id (next_addr i)) in 0<=q<64 /\
 Z.testbit (word st (id (result i))) ((q+NpcDeepLdCuts.rot st) mod 64)=true.
Proof.
 intros I T. destruct (decision _ _ _ H I T) as (j&J&S0&A&B).
 cbv zeta. rewrite (word_slot _ _ I J S0),B.
 split;[exact (proj1 (NpcDeepLdIqRpSelect.ready _ _ H _ J A))|].
 change (chosen j st ((NpcDeepLdIqRpSelect.addr st j+NpcDeepLdCuts.rot st) mod 64)=true).
 rewrite (NpcDeepLdIqRpSelect.address _ _ H _ J). unfold NpcDeepLdCuts.rot.
 rewrite Z.add_mod_idemp_l,Z.add_mod_idemp_r by lia.
 rewrite <-Z.add_assoc,Z.add_opp_diag_r,Z.add_0_r.
 rewrite (Z.mod_small _ _ (proj1 (NpcDeepLdIqRpSelect.ranked _ _ H _ J A))).
 exact (NpcDeepLdIqRpPass.chosen_here _ _ H _ J (NpcDeepLdIqRpSelect.selects _ _ J A)).
Qed.
End Circuit.
End NpcDeepLdIqRpSelo.
