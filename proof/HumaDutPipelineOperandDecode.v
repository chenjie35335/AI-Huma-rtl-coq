From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadTree HumaDutReadTree20 HumaDutReadRoute.
From Huma Require Import HumaDutReadTree15 HumaDutNoWrite HumaDutRdDecode.
From Huma Require Import HumaDutStore.
Module PipelineOperandDecode.
Import Bus LoadLogic ReadTree ReadRoute NoWrite.
Definition routes (b:bool):=tests (if b then Decode20.enables else Decode15.enables).
Definition extra := [Entry 209169 102 8227 Code; Entry 209176 103 4131 Code; Entry 209190 104 35 Code;
 Entry 209744 152 28771 Code; Entry 209749 153 24675 Code; Entry 209754 154 20579 Code;
 Entry 209769 155 16483 Code; Entry 209772 156 4195 Code; Entry 209777 157 99 Code].
Definition rows:=extra++entries.
Definition wired t:=
  row_at cells 198 (ix t) = Some (eqn (pin t) (test (RV.lit 32 (lit t)) (expr (kind t)))) /\
  0 <= lit t < 2^32.
Lemma certified t:In t rows -> wired t.
Proof.
 unfold rows. rewrite in_app_iff. intros [I|I].
 - assert (T:Forall wired extra) by (do 9 (constructor;[split;[vm_compute;reflexivity|cbn [lit];lia]|]);constructor).
   exact (proj1 (Forall_forall _ _) T _ I).
 - destruct (proj1 (Forall_forall _ _) NoWrite.certificate _ I) as [X [Y _]]. exact (conj X Y).
Qed.
Lemma compare d st t : observed d st -> wired t -> flag st (pin t) = RdDecode.matches_word (word st 209152) t.
Proof.
  intros H [T C]. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H _ _ _ _ _ _ T).
  pose proof (RdDecode.read _ _ H (kind t)) as A.
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  set (x:=RdDecode.pattern (word st 209152) (kind t)) in *.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((lit t mod 2^32) =? (x mod 2^32))))) =
    NativeStore.value 1 (Z.b2z (lit t =? x mod 2^32))).
  rewrite (Z.mod_small _ _ C). destruct (_ =? _);reflexivity.
Qed.
Definition selector b o f g e:=
 existsb (Z.eqb (pin e)) (routes b) &&
 match kind e with
 | Rtype=>lit e =? parts g (parts (parts 0 f 10 3) (parts 0 o 5 7) 13 12) 7 25 mod 2^32
 | Code=>lit e =? parts (parts 0 f 17 3) (parts 0 o 5 7) 20 12 mod 2^32
 | _=>false end.
Definition hit b o f g:=existsb (selector b o f g) rows.
Definition uses x b:=hit b (x mod 128) (bitSlice x 12 15) (bitSlice x 25 32)=true.
Lemma used d st b : observed d st -> uses (word st 209152) b -> any st (routes b)=true.
Proof.
 intros H I. unfold uses,hit in I. apply existsb_exists in I as (e&V&G).
 unfold selector in G. apply andb_prop in G as [P G]. apply existsb_exists in P as [j [J E]].
 apply Z.eqb_eq in E. subst j. apply existsb_exists. exists (pin e). split;[exact J|].
 rewrite (compare _ _ _ H (certified _ V)). unfold RdDecode.matches_word.
 assert (Q:bitSlice (word st 209152) 0 7=word st 209152 mod 128).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. now rewrite Z.div_1_r. }
 destruct (kind e);try discriminate;cbn [RdDecode.pattern];rewrite Q;exact G.
Qed.
End PipelineOperandDecode.
