From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprIqOneHot.
From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutCsrPathRowRead HumaDutCsrPathRowIssue HumaDutCsrNormalSlotMux
 HumaDutStqDataTag HumaDutStqFastTypeQBWakeCsrOrder.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrCap HumaDutStqFastTypeQBWakeCsrReady.
Module StqFastTypeQBWakeCsrPick.
Import ReadZero MatchTree MatchExtract MatchFtqBus CsrPathRowRead.
Lemma merge x y : bitSlice x 0 1=1 -> bitSlice y 0 1=1 ->
 Z.testbit (Z.land (Z.land x y) (2^64-1)) 0=true.
Proof.
 intros X Y. rewrite !Z.land_spec,<- (Reclaim.extract x 0 ltac:(lia)),<- (Reclaim.extract y 0 ltac:(lia)).
 change (0+1) with 1. now rewrite X,Y.
Qed.
Lemma low_bit d st t k :
 observed d st -> well t -> width_of_tree t=64 -> seek t 0 1=Some (k,0) ->
 0<=word st k<2^1 -> flag st k=true -> bitSlice (MatchTree.contents st t) 0 1=1.
Proof.
 intros H W B A R F. exact (eq_trans (MatchExtract.full _ _ _ 0 1 _ H W ltac:(lia) ltac:(lia) ltac:(lia) A R)
   (proj1 (Z.eqb_eq _ _) F)).
Qed.
Lemma selected d st : observed d st -> flag st 17320=true -> flag st 15821=true ->
 StqFastTypeQBWakeCsrOrder.ready st O=true.
Proof.
 intros H V0 K.
 destruct (proj1 (andb_true_iff _ _) CsrPathRowRead.proper) as [X Y].
 pose proof (checked _ _ X) as A. pose proof (checked _ _ (proj1 (forallb_forall _ _) Y O (proj2 (in_seq 6 0 O) ltac:(lia)))) as B.
 destruct (row_mask O ltac:(lia)) as [P [V D]].
 pose proof (evaluate _ _ _ H B) as E1.
 assert (W1:width_of_tree (right O)=64) by reflexivity.
 rewrite W1 in E1.
 pose proof (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
   (clear_bits d st 64 ltac:(lia) _ _ _ _ (evaluate _ _ _ H A) E1)) as E.
 assert (Mask:good d st 64 (op (mask O)) (2^64-1)).
 { split;[lia|]. exact (Frame.compute _ _ H 26929 64 0 269 (VExprUniOp VUniNeg (RV.resize 64 (RV.lit 64 0)))
     (2^64-1) ltac:(vm_compute;reflexivity) eq_refl). }
 pose proof (wiring _ _ H _ _ _ _ _ _ V ltac:(lia)
    (clear_bits d st 64 ltac:(lia) _ (op (mask O)) _ _ E Mask)) as R.
 change (Z.testbit (word st (id (GprIqOneHot.source O))) 0=true).
 rewrite (same _ _ _ _ _ R). apply merge.
 - exact (low_bit _ _ _ _ H A eq_refl (at_bit O ltac:(lia)) (proj1 (PhysicalPc.get _ _ H 17320 1 117 698 ltac:(vm_compute;auto))) V0).
 - exact (low_bit _ _ _ 15821 H B W1 eq_refl (proj1 (PhysicalPc.get _ _ H 15821 1 21 85 ltac:(vm_compute;auto))) K).
Qed.
Definition waiting st:=flag st 237029 || flag st 237030 || flag st 237031.
Lemma blocked init env s t p q :
 DutTrace.legal init env s p -> CsrPathRowIssue.entry s t p O O ->
 CsrNormalSlotMux.load (fst(s p))=true -> (S t<q<=p)%nat ->
 StqFastTypeQBWakeCsrOrder.ready (fst(s q)) O=false -> waiting (fst(s q))=true.
Proof.
 intros L X G Q Y.
 destruct (StqFastTypeQBWakeCsrCap.before _ _ _ _ _ _ L X G Q) as [V W].
 destruct (Frame.at_edge _ _ _ _ (StqDataTag.prefix _ _ _ _ _ L (proj2 Q))) as [d H].
 destruct (waiting (fst(s q))) eqn:A;[reflexivity|].
 unfold waiting in A. rewrite !orb_false_iff in A. destruct A as [[B C] D].
 rewrite (selected _ _ H (StqFastTypeQBWakeCsrReady.ready H V B C D)
    (StqFastTypeQBWakeCsrCap.cap _ _ H W)) in Y. discriminate.
Qed.
End StqFastTypeQBWakeCsrPick.
