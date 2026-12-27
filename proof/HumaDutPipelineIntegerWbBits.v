From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineIntegerWbCross HumaDutPipelineIntegerWbData
 HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase HumaDutPipelineStoreBefore
 HumaDutStqDataVersion HumaDutArbReplay HumaDutArbResults HumaDutPipelineLoadBits
 HumaDutStqProtocol HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode.
Module PipelineIntegerWbBits.
Import PipelineIntegerReplay StqDataVersion.
Definition address old i:=if StqStaMode.direct old then 32 else
 if PtwRefFault.table (bitSlice (WalkNext.data old i) 65 97) then 12 else 22.
Lemma modulus old i:PipelineLoadBase.modulus old i=2^address old i.
Proof. unfold PipelineLoadBase.modulus,address. destruct (StqStaMode.direct old);[reflexivity|].
 destruct (PtwRefFault.table _);reflexivity. Qed.
Lemma addr_width old i:0<=address old i.
Proof. unfold address. destruct (StqStaMode.direct old);[lia|]. destruct (PtwRefFault.table _);lia. Qed.
Lemma data_width env s j:0<=PipelineStoreBefore.width env s j.
Proof. unfold PipelineStoreBefore.width,StqProtocol.bits. destruct (8227=?_);[lia|]. destruct (4131=?_);lia. Qed.
Definition added a b w:=exists i,0<=i<w /\ Z.testbit a i=true /\ Z.testbit b i=false.
Lemma low a b w:0<=w -> Z.lor a b=a ->
 b mod 2^w<=a mod 2^w /\ (a mod 2^w<>b mod 2^w <-> added a b w).
Proof.
 intros W Or. pose (x:=a mod 2^w). pose (y:=b mod 2^w). pose (d:=Z.lxor x y).
 assert (P:0<2^w) by (apply Z.pow_pos_nonneg;lia).
 assert (X:0<=x) by exact (proj1 (Z.mod_pos_bound a _ P)).
 assert (Y:0<=y) by exact (proj1 (Z.mod_pos_bound b _ P)).
 assert (D:0<=d) by (apply Z.lxor_nonneg;lia).
 assert (Mask:forall i,Z.testbit d i=true <->
          0<=i<w /\ Z.testbit a i=true /\ Z.testbit b i=false).
 { intro i. unfold d,x,y. rewrite Z.lxor_spec,!Z.testbit_mod_pow2 by lia.
   destruct (Z_lt_dec i 0) as [G|G].
   - rewrite !Z.testbit_neg_r by lia. destruct (i<?w);simpl;split;[discriminate|lia|discriminate|lia].
   - pose proof (f_equal (fun u=>Z.testbit u i) Or) as H. cbn beta in H. rewrite Z.lor_spec in H.
     destruct (i<?w) eqn:B;[apply Z.ltb_lt in B|apply Z.ltb_ge in B;split;[discriminate|lia]].
     destruct (Z.testbit a i),(Z.testbit b i);simpl in *;intuition (try lia;discriminate). }
 assert (Disjoint:Z.land y d=0).
 { apply Z.bits_inj_0. intro i. rewrite Z.land_spec. destruct (Z.testbit d i) eqn:R;[|apply Bool.andb_false_r].
   apply Mask in R as [J [_ B]]. unfold y. rewrite Z.mod_pow2_bits_low,B by lia. reflexivity. }
 assert (Add:y+d=x).
 { rewrite Z.add_nocarry_lxor by exact Disjoint. unfold d. apply Z.bits_inj. intro t.
   rewrite !Z.lxor_spec. destruct (Z.testbit x t),(Z.testbit y t);reflexivity. }
 fold x y. split;[lia|]. split.
 - intro Ne. exists (Z.log2 d). apply Mask. apply Z.bit_log2. lia.
 - intros (i&J&A&B) Eq. pose proof (proj2 (Mask i) (conj J (conj A B))) as T.
   assert (d=0) by lia. rewrite H,Z.bits_0 in T. discriminate.
Qed.
Definition extra (s:nat->IFF) p (v:nat*Z) w:=
 exists i y,0<=i<w /\ In y (ArbResults.results (fst(s p)) (snd v)) /\
 Z.testbit y i=true /\ Z.testbit (fetch s v) i=false.
Section Step.
Variables (s:nat->IFF) (p k n:nat) (v:nat*Z) (w:Z).
Hypothesis NZ:snd v<>0.
Hypothesis W:0<=w.
Hypothesis C:PipelineIntegerWbCross.changed s p k (fst v) n (snd v).
Let a:=merged s p (snd v).
Let b:=fetch s v.
Lemma grows:Z.lor a b=a.
Proof.
 destruct C as (_&_&u&q&_&_&(_&_&_&tail&_&_&O&_)&_&R&_).
 unfold a,b,fetch. rewrite (proj2 (Z.eqb_neq _ _) NZ),R. exact O.
Qed.
Theorem strict:a mod 2^w<>b mod 2^w <-> b mod 2^w<a mod 2^w.
Proof. pose proof (proj1 (low _ _ _ W grows)). lia. Qed.
Theorem extra_iff:a mod 2^w<>b mod 2^w <-> extra s p v w.
Proof.
 rewrite (proj2 (low _ _ _ W grows)). split.
 - intros (i&I&H&B). apply PipelineLoadBits.driven in H as (y&Y&T). exists i,y. auto.
 - intros (i&y&I&Y&T&B). exists i. split;[exact I|]. split;[|exact B].
   apply PipelineLoadBits.driven. exists y. exact (conj Y T).
Qed.
Theorem equal_iff:a mod 2^w=b mod 2^w <-> ~extra s p v w.
Proof. rewrite <-extra_iff. lia. Qed.
End Step.
End PipelineIntegerWbBits.
