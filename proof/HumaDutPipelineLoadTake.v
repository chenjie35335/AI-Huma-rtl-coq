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

From Huma Require Import HumaDutPipelineLoadWordBank HumaDutNpcBankCheck HumaDutReadZero
 HumaDutLoadCore HumaDutNpcDeepLdWires HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineWriteDc HumaDutExLoadResponse
 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadWordMux HumaDutPipelineLoadFallback
 HumaDutPipelineLoadSample HumaDutPipelineLoadRawBypass HumaDutReadRoute
 HumaDutResultCheck HumaDutSelect.
Module PipelineLoadTake.
Import Bus LoadLogic ReadZero NpcBankCheck PipelineLoadRawBypass.
Local Notation f:=(ResultCheck.cache mask).
Lemma disabled d st b next:observed d st -> table f b next=true ->
 flag st (id (en b))=false ->
 flag st (id (guard b))=false /\ flag st (id (en next))=false.
Proof.
 intros H T F. split.
 - unfold table,base in T. rewrite !andb_true_iff in T. destruct T as [[[[[G _] W] _] E] _].
   pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A.
   assert (U:Select.good d st 1 (RV.lit 1 1) 1) by (split;[cbn;lia|reflexivity]).
   unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia)
     (drive_ok _ _ _ _ E) A U (PipelineLoadFallback.prior d st H _ W)) in F.
   destruct (flag st (id (guard b)));[discriminate|reflexivity].
 - exact (proj1 (PipelineLoadFallback.bypass _ _ H _ _ _ T F)).
Qed.
Definition paired n:=let q:=Z.of_nat n in let p:=path_at q in let r:=PipelineLoadWordPins.row q in
 (id (guard (mm p))=?id (PipelineLoadWordPins.mm r)) &&
 (id (guard (rs p))=?id (PipelineLoadWordPins.gate r)).
Lemma wiring:forallb paired (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma controls d st q:observed d st -> 0<=q<64 ->
 let p:=path_at q in
 flag st (id (guard (mm p)))=PipelineLoadWordMux.device st q /\
 flag st (id (guard (rs p)))=PipelineLoadWordMux.cached st q.
Proof.
 intros H Q p.
 pose proof (proj1 (forallb_forall _ _) wiring (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 unfold paired in Y. rewrite Z2Nat.id in Y by lia. cbv zeta in Y.
 rewrite andb_true_iff,!Z.eqb_eq in Y. destruct Y as [Y1 Y2]. fold p in Y1,Y2.
 pose proof (proj1 (forallb_forall _ _) PipelineLoadWordPins.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold PipelineLoadWordPins.test in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as [[[[[[[[_ U] T] _] _] C] E1] E2] E3].
 apply Z.eqb_eq in E1,E2,E3. apply drive_ok in C.
 pose proof (logical _ _ H _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_ok _ _ _ U))
   (tap_bit _ _ H _ _ _ (width_ok _ _ _ T))) as G.
 rewrite Y1,Y2,E1. split;[reflexivity|].
 unfold PipelineLoadWordMux.cached,PipelineWriteDc.returned.
 rewrite (ReadRoute.bit_value _ _ _ _ G),E2,E3,(proj2 (PipelineWriteDc.linked_q _ Q)).
 reflexivity.
Qed.
Theorem inactive d st q : observed d st -> 0<=q<64 -> PipelineLoadSample.taking st q=false ->
 PipelineLoadWordMux.device st q=false /\ PipelineLoadWordMux.cached st q=false /\
 flag st (id (guard (rp (path_at q))))=false.
Proof.
 intros H Q F.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff in X. destruct X as [[[[[[[[A B0] C] _] _] _] _] Y] _].
 apply Z.eqb_eq in Y. unfold PipelineLoadSample.taking in F. rewrite <-Y in F.
 destruct (disabled _ _ _ _ H A F) as [J Fa].
 destruct (disabled _ _ _ _ H B0 Fa) as [K Fb].
 destruct (controls _ _ q H Q) as [D M].
 rewrite <-D,<-M. exact (conj J (conj K (proj1 (disabled _ _ _ _ H C Fb)))).
Qed.
End PipelineLoadTake.
