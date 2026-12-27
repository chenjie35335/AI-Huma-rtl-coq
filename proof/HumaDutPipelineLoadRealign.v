From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutPipelineLoadExtract.
Module PipelineLoadRealign.
Import PipelineLoadExtract LoadLogic.
Definition off addr:=8*(addr mod 4).
Definition position z addr:=Z.shiftl z (off addr) mod 2^32.
Lemma offset addr:parts (bitSlice addr 0 2) 0 2 3=off addr.
Proof.
 unfold parts,off. rewrite bitSlice_alt by lia. unfold bitSlice'.
 rewrite Z.pow_0_r,Z.div_1_r. change (Z.lor (Z.shiftl (addr mod 4 mod 4) 3) 0=8*(addr mod 4)).
 rewrite Z.lor_0_r,Z.shiftl_mul_pow2,Z.mod_mod by lia. lia.
Qed.
Lemma slice z addr lo hi:0<=lo<=hi -> hi+off addr<=32 ->
 bitSlice (lane (position z addr) addr) lo hi=bitSlice z lo hi.
Proof.
 intros T W. assert (O:0<=off addr) by (unfold off;pose proof (Z.mod_pos_bound addr 4 ltac:(lia));lia).
 unfold lane,position. rewrite offset. rewrite !bitSlice_alt by lia. unfold bitSlice'.
 rewrite <- !Z.shiftr_div_pow2 by lia. apply Z.bits_inj. intro n.
 destruct (Z_lt_ge_dec n 0);[now rewrite !Z.testbit_neg_r by lia|].
 destruct (Z_lt_ge_dec n (hi-lo)).
 - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
   rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia.
   rewrite Z.mod_pow2_bits_low,Z.shiftl_spec by lia. f_equal;lia.
 - now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Lemma aligned op z addr:LoadHistory.loads op=true ->
 (LoadHistory.bits op=16 -> addr mod 2=0) ->
 (LoadHistory.bits op=32 -> addr mod 4=0) ->
 extract op (lane (position z addr) addr)=extract op (z mod 2^32).
Proof.
 intros K A B. pose proof (Z.mod_pos_bound addr 4 ltac:(lia)) as H4. pose proof (Z.div_mod addr 4 ltac:(lia)). pose proof (Z.div_mod addr 2 ltac:(lia)). assert (X:addr mod 2=0 -> addr mod 4=0 \/ addr mod 4=2) by lia.
 assert (W:0<=off addr<=24) by (unfold off;lia).
 assert (Y:forall lo hi,0<=lo<=hi -> hi+off addr<=32 ->
  bitSlice (lane (position z addr) addr) lo hi=bitSlice (z mod 2^32) lo hi).
 { intros lo hi T U. rewrite slice by lia. rewrite !bitSlice_alt by lia. unfold bitSlice'.
   rewrite <- !Z.shiftr_div_pow2 by lia. apply Z.bits_inj. intro n.
   destruct (Z_lt_ge_dec n 0);[now rewrite !Z.testbit_neg_r by lia|].
   destruct (Z_lt_ge_dec n (hi-lo)).
   - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
     now rewrite Z.mod_pow2_bits_low by lia.
   - now rewrite !Z.mod_pow2_bits_high by lia. }
 unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [<-|[<-|[<-|[<-| <-]]]];cbv [LoadHistory.bits Z.eqb Pos.eqb] in A,B;
 unfold extract,extend,high;cbv [Z.eqb Pos.eqb];try (rewrite !Y by (unfold off in *;lia);reflexivity).
 unfold lane,position. rewrite offset. unfold off. rewrite (B eq_refl). change (8*0) with 0.
 rewrite Z.shiftl_0_r,Z.shiftr_0_r,Z.mod_mod by lia. reflexivity.
Qed.
End PipelineLoadRealign.
