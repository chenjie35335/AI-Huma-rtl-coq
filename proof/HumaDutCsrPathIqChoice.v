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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree.

From Huma Require Import HumaDutStateNextOnehot HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority.

From Huma Require Import HumaDutStateNextPriority.
Import MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.

From Huma Require Import HumaDutCsrPathFreeChoice.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutStqFastTypeQBTagReplay
 HumaDutStqFastTypeQBTagPort.
From Huma Require Import HumaDutCsrPathSnapClaim.
From Huma Require Import HumaDutCsrPathSnapLaunch HumaDutReclaim HumaDutStateNextPriority HumaDutStateNextOnehot.
Module CsrPathIqChoice.
Import CsrPathFreeChoice StqFastTypeQBTagPort CsrPathSnapClaim StateNextPriority CsrPathFreeChoice.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector q:(q<32)%nat ->
 word st (id (ctl q))=firstbit (contents st (bundle q)).
Proof.
 intro Q0. destruct (CsrPathFreeChoice.wiring _ Q0) as (W&Inv&Inc&D).
 pose proof (MatchTree.evaluate _ _ _ H W) as G.
 set (z:=contents st (bundle q)).
 change (good d st 8 (expr (bundle q)) z) in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 unfold inv in Inv. unfold incr in Inc. unfold mask in D.
  assert (I : ev d st (op (pin q 9)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (pin q 8)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
  split;[apply Z.mod_pos_bound;lia|exact A].
Qed.
Lemma chosen q i:(q<32)%nat -> (i<8)%nat -> selected st q i=true ->
 flag st (id (pin q (7-i)))=true.
Proof.
 intros Q I E.
 set (j:=(7-i)%nat). assert (J:(j<8)%nat) by (unfold j;lia).
 destruct (CsrPathSnapClaim.wires _ _ Q J) as (C&D&K).
 replace (7-j)%nat with i in K by (unfold j;lia).
 pose proof (proj1 (CsrPathFreeChoice.wiring _ Q)) as W.
 assert (Z:width_of_tree (bundle q)=8) by reflexivity.
 pose proof (MatchExtract.full _ _ _ (Z.of_nat i) 1 _ H W ltac:(lia) ltac:(lia) ltac:(lia) K
    (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)))) as Y.
 change ((bitSlice (word st (id (ctl q))) (Z.of_nat i) (Z.of_nat i+1)=?1)=true) in E.
 rewrite (vector q Q),(Reclaim.extract _ (Z.of_nat i) ltac:(lia)) in E.
 unfold firstbit in E. rewrite Z.land_spec in E.
 apply andb_true_iff in E as [E _].
 rewrite <- Reclaim.extract in E by lia.
 change ((MatchExtract.cut (contents st (bundle q)) (Z.of_nat i) 1=?1)=true) in E.
 rewrite Y in E. exact E.
Qed.
Theorem source q i:(q<32)%nat -> (i<8)%nat -> selected st q i=true ->
 StqFastTypeQBFireRoute.sent st (7-i)=true /\ StqFastTypeQBTagReplay.dec st (7-i)=Z.of_nat q.
Proof.
 intros Q I E. pose proof (chosen _ _ Q I E) as W.
 set (j:=(7-i)%nat) in *. assert (J:(j<8)%nat) by (unfold j;lia).
 destruct (CsrPathSnapClaim.wires _ _ Q J) as (C&D&K).
 destruct (StqFastTypeQBTagPort.pins _ J) as (_&_&_&_&_&_&T&_).
 pose proof (CsrPathSnapClaim.compare d st H _ _ (Z.of_nat q) T ltac:(lia) C) as M.
 destruct (CsrPathSnapLaunch.network _ J) as (_&_&_&U&V).
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ V (StqFastTypeQBFireRoute.launched H _ J)
    (tap_bit d st H _ _ _ (width_of _ _ _ U))) as X.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D X M) as N.
 rewrite (ReadRoute.bit_value _ _ _ _ N),!andb_true_iff,Z.eqb_eq in W.
 exact (conj (proj1 (proj1 W)) (proj2 W)).
Qed.
End Run.
End CsrPathIqChoice.
