From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic Pack Select.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutLoadAddress.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require HumaStoreChecker.

From Huma Require Import HumaDutStqDataHit.
From Huma Require Import HumaDutStqStaRows.
From Huma Require Import HumaDutLoadAddress.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqDataHit.

From Huma Require Import HumaDutStqFastTypeQBChoice HumaDutStqStaRows HumaDutStqStaMux
 HumaDutStqStaMatch HumaDutStqStaPort0 HumaDutStqStaPort1 HumaDutStqStaPort2.
From Huma Require Import HumaDutStqFastTypeQBDirectPins HumaDutPclenFifoBus.
Module StqFastTypeQBDirect.

Import StqStaRows StqStaMux StqFastTypeQBDirectPins StqFastTypeQBChoice.
Local Opaque StqUpdate.port_at StqUpdate.all tab StqStaMatch.paths links.
Definition lane i:=match i with 0=>s0|1=>s1|_=>s2 end.
Definition group (x y z:bool) := parts (Z.b2z z) (parts (Z.b2z y) (Z.b2z x) 1 1) 1 2.
Lemma point x y z i : 0<=i<3 -> Z.testbit (group x y z) i=true ->
 match i with 0=>x|1=>y|_=>z end=true.
Proof.
 intro I. assert (i=0 \/ i=1 \/ i=2) by lia.
 destruct H as [-> | [-> | -> ]];destruct x,y,z;first [reflexivity|discriminate].
Qed.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G:=(good d st).
Lemma merged p a b x y :
 drives p 3 (VExprBinOp VBinBOr a b) -> G 3 a x -> G 3 b y -> G 3 (ref p) (Z.lor x y).
Proof.
 intros R [X A] [Y C].
 assert (P:0<=Z.lor x y<2^3).
 { apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); auto;lia. }
 split;[exact P|]. apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|exact P|].
 unfold ev in A,C |- *. cbn [evalExpr]. rewrite A,C.
 change (value 3 (Z.lor ((x mod 2^3) mod 2^3) ((y mod 2^3) mod 2^3)) =
   value 3 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.

Definition covers e := exists x,G 3 e x /\
 forall i,0<=i<3 -> Z.testbit x i=true -> exists q,0<=q<64 /\ hit st q (lane i)=true.
Lemma single q : 0<=q<64 -> covers (triple q).
Proof.
 intro Q. destruct (StqStaRows.valid _ Q) as (X&Y&Z&_).
 destruct StqStaRows.ok as [S0 [S1 S2]].
 exists (group (hit st q s0) (hit st q s1) (hit st q s2)). split.
 - unfold group,triple,hit.
   rewrite <- (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S0) X (StqStaMatch.from_list _ _ _ _ StqStaPort0.holds Q)),
     <- (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S1) Y (StqStaMatch.from_list _ _ _ _ StqStaPort1.holds Q)),
     <- (StqDataHit.hit _ _ H _ _ _ _ Q (proj1 S2) Z (StqStaMatch.from_list _ _ _ _ StqStaPort2.holds Q)).
   apply (LoadAddress.combine _ _ 1 2);try lia;[exact (enabled_bit _ _ H _ Z)|].
   apply (LoadAddress.combine _ _ 1 1);try lia;[exact (enabled_bit _ _ H _ Y)|exact (enabled_bit _ _ H _ X)].
 - intros i I M. exists q. split;[exact Q|]. pose proof (point _ _ _ _ I M) as R.
   assert (i=0 \/ i=1 \/ i=2) by lia. destruct H0 as [-> | [-> | -> ]];exact R.
Qed.
Lemma network n : (n<64)%nat -> covers (front n).
Proof.
 induction n as [|n IH];intro N;[exact (single 0 ltac:(lia))|].
 destruct (IH ltac:(lia)) as (x&A&B). destruct (single (Z.of_nat (S n)) ltac:(lia)) as (y&C&D).
 exists (Z.lor x y). split;[exact (merged _ _ _ _ _ (step n ltac:(lia)) A C)|].
 intros i I. rewrite Z.lor_spec,orb_true_iff. intros [T|T];[apply B|apply D];assumption.
Qed.
Theorem active i : 0<=i<3 -> selected st i=true -> exists q,0<=q<64 /\ hit st q (lane i)=true.
Proof.
 intros I K. destruct (network 63%nat ltac:(lia)) as (x&[_ V]&P).
 change (ev d st (ref StqStaRequest.valid)=value 3 x) in V.
 pose proof (proj2 (full _ _ H StqStaRequest.valid 3 ltac:(lia) (proj1 StqStaRequest.checked))) as Y.
 rewrite V in Y. inversion Y. subst x.
 apply (P i I). unfold selected,grab in K. apply Z.eqb_eq in K.
 pose proof (PclenFifoBus.cut (word st (id StqStaRequest.valid)) i 1 0 ltac:(lia) ltac:(lia)) as D.
 rewrite K,Z.add_0_l in D. exact (eq_sym D).
Qed.
End Gates.
End StqFastTypeQBDirect.
