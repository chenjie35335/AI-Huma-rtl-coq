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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutExDivTrace.

From Huma Require Import HumaDutStateNextWindow.

From Huma Require Import HumaDutStateNextPushIndex HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally HumaDutStateNextPushSpan
 HumaDutStateNextDepth HumaDutCsrPathFreeHead HumaDutStateNextPool.
From Huma Require Import HumaDutCsrPathIqRingFire.
Module CsrPathIqRingSlot.
Import StateNextWindow StateNextDepth StateNextPushIndex StateNextPushSpan CsrPathIqRingFire.
Definition hidden st a:=depth st+distance st a<128.
Definition normal st:=flag st 89879=false /\ flag st 236994=false.
Lemma ordered st a h:address st h=a -> Z.of_nat h<depth st ->
 depth st+distance st a=128+Z.of_nat h.
Proof.
 intros E H. unfold address in E. unfold depth,distance in *.
 pose proof (Z.mod_pos_bound (word st 256300-head st) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.div_mod (word st 256300-head st) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.div_mod (head st+Z.of_nat h) 128 ltac:(lia)). lia.
Qed.
Lemma visible st a h:address st h=a -> Z.of_nat h<depth st -> ~hidden st a.
Proof. intros A B. pose proof (ordered _ _ _ A B). unfold hidden;lia. Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Let st:=fst(s j).
Let next:=fst(s(S j)).
Hypothesis R:ExDivTrace.rst env j=true.
Variable a:Z.
Hypothesis A:0<=a<128.
Hypothesis K:flag st (StateNextPool.enable a)=false.
Lemma tail_shift:distance next a=distance st a-rank st 8.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (G:rank st 8<=distance st a).
 { apply Z.nlt_ge. intro X. pose proof (proj2 (enabled d st a H A) X). congruence. }
 unfold next,distance. rewrite (tail _ _ _ _ L),R. unfold StateNextPushRank.position. fold st.
 unfold distance in G. pose proof (RobTally.range (frees st) 8).
 unfold rank in *.
 pose proof (Z.mod_pos_bound (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.mod_pos_bound (a-(word st 256300+RobTally.tally (frees st) 8) mod 128) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-word st 256300) 128 ltac:(lia)).
 pose proof (Z.div_mod (word st 256300+RobTally.tally (frees st) 8) 128 ltac:(lia)).
 pose proof (Z.div_mod (a-(word st 256300+RobTally.tally (frees st) 8) mod 128) 128 ltac:(lia)). lia.
Qed.
Lemma head_shift:normal st -> depth next<=depth st+rank st 8-pop st.
Proof.
 intros [Y Z]. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (B:pop st<=depth st) by exact (CsrPathFreeFire.bounded d st H).
 assert (G:0<=rank st 8) by exact (proj1 (RobTally.range (frees st) 8)).
 unfold next,depth. rewrite (tail _ _ _ _ L),(CsrPathFreeHead.step _ _ _ _ L),R.
 unfold CsrPathFreeHead.advance,StateNextPushRank.position. fold st. rewrite Y,Z. fold (pop st).
 unfold depth in B.
 pose proof (Z.mod_pos_bound (word st 256300-head st) 128 ltac:(lia)).
 pose proof (Z.div_mod (word st 256300-head st) 128 ltac:(lia)).
 pose proof (Z.div_mod (word st 256300+rank st 8) 128 ltac:(lia)).
 pose proof (Z.div_mod (head st+pop st) 128 ltac:(lia)).
 set (d0:=(word st 256300+rank st 8) mod 128-(head st+pop st) mod 128).
 pose proof (Z.div_mod d0 128 ltac:(lia)). pose proof (Z.mod_pos_bound d0 128 ltac:(lia)).
 unfold d0 in *. lia.
Qed.
Lemma preserved:normal st -> hidden st a -> hidden next a.
Proof.
 intros U X. pose proof (head_shift U). pose proof tail_shift. unfold hidden in *.
 pose proof (proj1 (RobTally.range (CsrPathFreeFire.used st) 8)). unfold pop in *. lia.
Qed.
Lemma consumed h:normal st -> address st h=a -> Z.of_nat h<pop st -> hidden next a.
Proof.
 intros U X G. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (B:pop st<=depth st) by exact (CsrPathFreeFire.bounded d st H).
 pose proof (ordered st a h X ltac:(lia)).
 pose proof (head_shift U). pose proof tail_shift. unfold hidden in *. lia.
Qed.
End Run.
End CsrPathIqRingSlot.
