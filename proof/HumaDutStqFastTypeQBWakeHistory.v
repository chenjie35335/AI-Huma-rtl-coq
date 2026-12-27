From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStqFastTypeQBDRow.
Import ReadZero.
From Huma Require Import HumaDutBus HumaDutTrace HumaDutEdge.
Import Bus.
From Huma Require Import HumaDutStqFastTypeQBWakeEdge.
Import StqFastTypeQBWakeEdge.
From Huma Require Import HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBDHistory
 HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots
 HumaDutStqFastTypeQBStdBus HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
Module StqFastTypeQBWakeHistory.
Import StqFastTypeQBDHistory StqFastTypeQBDRow StqFastTypeQBStdSlots StqFastTypeQBWakeBus.
Local Opaque compact current.
Module B := StqFastTypeQBStdBus.
Lemma assigned init env s j i t b :
 DutTrace.legal init env s j -> (i<16)%nat -> wrote env s j i t b ->
 tag (fst(s j)) i=StqFastTypeQBDTag.tag s (S t) b.
Proof.
 intros L I X. pose proof X as [[U _] [K A]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [e D].
 destruct (proj1 (StqFastTypeQBDTag.fields _ K)) as (v&W&O&E).
 destruct (proj1 (lane _ K)) as [V F].
 pose proof (B.slice _ _ _ 147 7 _ D V ltac:(lia) ltac:(lia) ltac:(lia) W) as Y.
 unfold B.read,pick in Y. rewrite O,E in Y.
 unfold StqFastTypeQBDTag.tag. rewrite <-Y.
 unfold tag. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (StqFastTypeQBWakeBus.width _ I))) as R.
 rewrite <- (Z.mod_small _ _ R) at 1.
 apply Z.bits_inj. intro r. unfold StqWrite.cut.
 rewrite MatchDiagTrace.slice_bits by lia.
 destruct ((r<?0)||(7<=?r)) eqn:Pr.
 { rewrite orb_true_iff,Z.ltb_lt,Z.leb_le in Pr. destruct Pr;[apply Z.testbit_neg_r|apply Z.mod_pow2_bits_high];lia. }
 rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in Pr. rewrite Z.mod_pow2_bits_low by lia.
 assert (T:0<=r<StqFastTypeQBDRow.width Operand) by exact Pr.
 change (Z.testbit (word (fst(s j)) (id (regid Operand i))) r=Z.testbit (B.val (fst(s(S t))) (compact b)) (r+147)).
 rewrite <- (present _ _ Operand _ _ H I T).
 apply eq_true_iff_eq. rewrite (row_history _ _ _ _ _ Operand _ L ltac:(lia) I T).
 replace (r+147) with (shift Operand + probe Operand r) by (unfold probe;cbn [shift base];lia).
 split.
 - intros (u&l&G&Z). pose proof (StqFastTypeQBDUnique.update _ _ _ _ _ _ _ _ X G) as Eq. subst u.
   destruct G as [_ [M N]]. rewrite (StqFastTypeQBDUnique.compact _ _ _ _ _ D I K M A N). exact Z.
 - intro Z. exists t,b. exact (conj X Z).
Qed.
Lemma reason init env s j i t b :
 DutTrace.legal init env s j -> (i<16)%nat -> wrote env s j i t b ->
 waiting (fst(s j)) i=false ->
 incoming (fst(s(S t))) i=false \/
 exists p,(S t<p<j)%nat /\ awakened (fst(s p)) (StqFastTypeQBDTag.tag s (S t) b)=true.
Proof.
 induction j as [|j IH]; intros L I X W;pose proof (earlier _ _ _ _ _ _ X) as [T U];[lia|].
 destruct (back _ _ _ _ _ _ X) as [[Y Z]|[Y [P [Z A]]]].
 - subst j. rewrite (StqFastTypeQBWakeEdge.edge _ _ _ _ _ L I U),Z in W. now left.
 - rewrite (StqFastTypeQBWakeEdge.edge _ _ _ _ _ L I P),Z in W.
   pose proof (DutEdge.previous _ _ _ _ L) as Lj. destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
   destruct (picked (fst(s j)) i) eqn:E.
   + right. exists j. split;[lia|]. rewrite (select _ _ _ H I),(assigned _ _ _ _ _ _ _ Lj I A) in E. exact E.
   + cbn [negb] in W. rewrite andb_true_r,orb_false_iff in W.
     destruct (IH Lj I A (proj1 W)) as [G|(p&V&D)];[now left|right;exists p;split;[lia|assumption]].
Qed.
End StqFastTypeQBWakeHistory.
