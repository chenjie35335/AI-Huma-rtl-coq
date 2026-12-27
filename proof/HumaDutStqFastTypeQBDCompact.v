From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic Select.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally.

From Huma Require Import HumaDutStqFastTypeQBDRank HumaDutStqFastTypeQHit HumaDutStqFastTypeQBStdDispatch HumaDutStqFastTypeQSend
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQGrant HumaDutStqFastTypeQBStdCompact HumaDutStqFastTypeQBStdTree
 HumaDutStqFastTypeQBStdCause HumaDutNpcDeepPickSelect HumaDutLdOwnerClass HumaDutReadRoute.
Module StqFastTypeQBDCompact.
Import Stq StqWrite StqUpdate StqFastTypeQBDRank.
Definition arg i:=slice (acc i 7) 4 0 3.
Definition expr i j:=match j with O=>VExprUniOp VUniNot (arg i)
 | S _=>VExprBinOp VBinEq (arg i) (RV.lit 3 (Z.of_nat j)) end.
Lemma tags i j : (i<8)%nat -> (j<4)%nat -> drives (StqFastTypeQBStdDispatch.selected j i) 1 (expr i j).
Proof. intros I J. do 8 (destruct i;[do 4 (destruct j;[vm_compute;reflexivity|]);lia|]);lia. Qed.
Lemma gate i : (i<7)%nat ->
 drives (source i) 1 (VExprBinOp VBinLAnd (RobTally.raw i) (ref (StqFastTypeQSend.store i))).
Proof. intro I. do 7 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma truncated i : (i<8)%nat -> good d st 3 (arg i) (rank st i).
Proof.
 intro I. destruct (StqFastTypeQBDRank.valid i 7 I ltac:(lia)) as [_ D].
 assert (K:member (row_at cells) (acc i 7) 4).
 { unfold member. unfold drives in D. cbv zeta in D. rewrite D. split;reflexivity. }
 destruct (fragment d st H _ 4 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K) as [_ V].
 assert (R:0<=rank st i<8) by (unfold rank;pose proof (RobTally.range (req st) i);lia).
 unfold grab in V. rewrite (Stq.result d st H _ _ _ _ D (proj2 (total d st H i I))),
    cut_zero,(Z.mod_small (rank st i) (2^3) R) in V by lia. exact (conj R V).
Qed.

Import StqFastTypeQBStdTree StqFastTypeQBStdDispatch.
Lemma routed p t i : (i<8)%nat -> spec p t -> route st t i -> flag_of st (selected p i)=true.
Proof.
 induction t as [l k r|l a U b V];intro I.
 - intros [N [S D]] [<- X]. unfold pick in X. rewrite N in X.
   assert (E:flag st (id (ctrl r))=true) by (unfold flag;change ((word st (Bus.key r)=?1)=true);now rewrite X).
   rewrite (ReadRoute.bit_value d st _ _ (Stq.conjunction _ _ H _ _ _ _ _ D
      (flagbit d st H _ (StqFastTypeQHit.width _ _ (links k I))) (flagbit _ _ H _ S))) in E.
   exact (proj2 (andb_prop _ _ E)).
 - intros [A B] [T|T];[exact (U I A T)|exact (V I B T)].
Qed.

Lemma selected_index i j : (i<8)%nat -> (j<4)%nat ->
 route st (StqFastTypeQBStdCompact.ports j) i -> rank st i=Z.of_nat j.
Proof.
 intros I J R. pose proof (routed _ _ _ I (layout j J) R) as V.
 pose proof (NpcDeepPickSelect.compare d st H (arg i) _ j _ (tags _ _ I J) ltac:(lia) (truncated i I)) as C.
 unfold flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ C),Z.eqb_eq in V. exact V.
Qed.
Lemma counted i n : (i<7)%nat -> StqFastTypeQBStdCause.dispatched st n i -> req st i=true.
Proof.
 intros I V. assert (J:(i<8)%nat) by lia.
 destruct V as (p&P&_&V). destruct (dispatch _ _ H p i P J V) as [A [F G]].
 destruct (StqFastTypeQSend.checked i J) as (_&_&_&_&_&_&_&_&_&_&W&S&_).
 pose proof (StqFastTypeQSend.wanted d st H i J) as K.
 unfold StqFastTypeQRank.req in G. rewrite <- (proj2 (proj2 (proj2 (StqFastTypeQGrant.links _ J)))) in G.
 rewrite K in G. unfold req,flag_of. rewrite (ReadRoute.bit_value _ _ _ _
   (LdOwnerClass.both _ _ H _ _ _ _ _ (gate _ I) (RobTally.offered d st H i J) (flagbit _ _ H _ S))).
 exact G.
Qed.
End Logic.
End StqFastTypeQBDCompact.
