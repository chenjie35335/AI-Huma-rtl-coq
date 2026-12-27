From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathFreeClaim.

From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqOnceRank HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathIqRingSlot HumaDutCsrPathIqRingAcross HumaDutCsrPathIqRingEnd
 HumaDutCsrPathIqRingFinish.
From Huma Require Import HumaDutCsrPathIqFillVacated HumaDutCsrPathIqRingFire.
Module CsrPathIqFillClosure.
Import CsrPathIqOnceRank CsrPathIqFillVacated CsrPathIqRingSlot CsrPathIqRingAcross
 CsrPathFreeClaim CsrPathIqRingFinish WbRobRetained.
Definition settle env s k:=
 forall u h p a,(0<u<k)%nat -> (h<8)%nat -> ExDivTrace.rst env u=true ->
 alloc (fst(s u)) h=true -> claim env s u h p a ->
 forall q,(u<=q<k)%nat -> stays env s a p (S q) ->
 flag (fst(s q)) 89879=true -> front (fst(s u)) h=a.
Theorem partial init env s k : DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 (forall j,(j<k)%nat -> flushed env s j) -> CsrPathIqOnceRank.recycle env s k.
Proof.
 intros L N P F j i u h p t a (Y&J&H&I&T) Ord R R0 E E0 C C0 W.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (granted _ _ _ _ _ _ _ (prefix _ _ _ _ u Lj (proj2 Y)) (proj1 Y) H E C)
   as (A&B&l&b&M&K&X&_).
 destruct (granted _ _ _ j _ _ _ Lj ltac:(lia) I E0 C0) as (A0&B0&m&b0&M0&K0&X0&_).
 pose proof (CsrPathIqRingEnd.past init env s j Lj ltac:(intros x b1 Z;apply N;lia) ltac:(intros x Z;apply P;lia) u h p l a A X C
    ltac:(intros q Q;exact (F j J u h p a ltac:(lia) H R E C q Q)) t j i m ltac:(lia) A0 X0 Ord T ltac:(intros x G;apply W;lia)) as D.
 destruct (CsrPathIqRingFire.consumed _ _ _ _ _ _ _ _ Lj C0 X0) as (_&z&Z&Addr&G&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ t Lj ltac:(lia))) as [d Obs].
 exact (visible _ _ _ Addr (Z.lt_le_trans _ _ _ G (CsrPathFreeFire.bounded _ _ Obs)) D).
Qed.
Theorem flushed_at init env s k : DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 settle env s k -> flushed env s k.
Proof.
 induction k as [k IH] using lt_wf_ind. intros L N P F.
 assert (G:CsrPathIqOnceRank.recycle env s k).
 { apply (partial _ _ _ _ L N P). intros j J.
   apply (IH j J (prefix _ _ _ _ j L ltac:(lia)) ltac:(intros x b1 Z;apply N;lia)
     ltac:(intros x Z;apply P;lia)).
   intros u h p a U H R E C q Q. exact (F u h p a ltac:(lia) H R E C q ltac:(lia)). }
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P (retired_once _ _ _ _ L N P G)) as A.
 intros u h p a U H R E C q Q W X.
 pose proof (F u h p a U H R E C q Q W X) as D.
 pose proof (CsrPathIqFillVacated.retired _ _ _ _ L N P A u h p a U H R E C D q Q W) as Y.
 exact (flush _ _ _ _ a (prefix _ _ _ _ (S q) L ltac:(lia)) (proj1 (W q
   ltac:(destruct C as (v&t&m&b&D0&Z&_);pose proof (proj1 Z);pose proof (proj1 (proj1 D0));lia))) X Y).
Qed.
Theorem once init env s k : DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 settle env s k -> CsrPathIqOncePool.retired env s k.
Proof.
 intros L N P F. exact (CsrPathIqRingFinish.once _ _ _ _ L N P (flushed_at _ _ _ _ L N P F)).
Qed.
End CsrPathIqFillClosure.
