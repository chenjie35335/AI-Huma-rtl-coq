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

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutLoadCore HumaDutReadRoute.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus.
From Huma Require Import HumaDutBus HumaDutGuard.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqActive HumaDutNpcDeepLdIqWakePins
 HumaDutNpcDeepLdIqWakeEdge HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepLdIqWakeMask HumaDutGprIqOrder.
Module PipelineHeldMask.
Import NpcDeepLdIqWakePins NpcDeepLdIqWakeEdge MatchTree MatchExtract MatchFtqBus NpcDeepLdIqWakeMask.
Lemma chosen d st i b l: observed d st -> (i<64)%nat -> (l<7)%nat ->
 pick st 1 (GprIqLayout.put i l)=1 -> incoming b st i=true -> flag st (id (request b l))=true.
Proof.
 intros H I L0 A Z.
 pose proof (proj2 (in_seq 64 0 i) ltac:(lia)) as K.
 pose proof (MatchExtract.checked _ _ (proj1 (forallb_forall _ _) GprIqActive.valid _ K)) as V.
 pose proof (proj1 (forallb_forall _ _) cert _ K) as T. apply andb_true_iff in T.
 assert (P:test (WbRobMask.cache [768;769;770;771;772;773;774;775]%nat) b i=true) by (destruct b;tauto).
 unfold test in P. apply andb_true_iff in P as [D E]. apply StqFastTypeQBDMask.drives_ok in D,E.
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 7 ltac:(lia) _ _ _ _ (evaluate _ _ _ H V) (evaluate _ _ _ H (valid b)))) as [N Y].
 set (x:=Z.land (MatchTree.contents st (GprIqActive.bus i)) (MatchTree.contents st (pack b))) in *.
 assert (G:PhysicalGuard.read d st (id (birth (line b i))) (negb (x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op in *. cbn [evalExpr] in Y |- *.
   rewrite Y. change (value 1 (Z.land ((Z.b2z (negb ((x mod 2^7)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (x=?0)))).
   rewrite (Z.mod_small _ _ N). destruct (x=?0);reflexivity. }
 unfold incoming in Z. rewrite (ReadRoute.bit_value _ _ _ _ G),negb_true_iff,Z.eqb_neq in Z.
 apply not_false_iff_true. intro Q. apply Z. apply Z.bits_inj. intro h.
 destruct (Z_lt_ge_dec h 0);[now rewrite !Z.testbit_neg_r by lia|].
 rewrite Z.bits_0. destruct (Z_lt_ge_dec h 7).
 2:{ rewrite <- (Z.mod_small _ _ N). apply Z.mod_pow2_bits_high;lia. }
 replace h with (Z.of_nat (Z.to_nat h)) by lia.
 set (j:=Z.to_nat h). assert (J:(j<7)%nat) by (unfold j;lia).
 unfold x. rewrite Z.land_spec,(get _ _ _ _ H J),<- Reclaim.extract by lia.
 pose proof (extract st _ (Z.of_nat j) 1 _ _ V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat j+1<=7);lia) (GprIqActive.member i j J)) as M.
 change (cut (MatchTree.contents st (GprIqActive.bus i)) (Z.of_nat j) 1=pick st 1 (GprIqLayout.put i j)) in M.
 unfold cut,StqWrite.cut in M. rewrite M,(proj2 (GprIqOrder.selected _ _ H _ _ I L0 A) j J).
 destruct (Nat.eqb_spec l j) as [<-|X];[rewrite Q|];reflexivity.
Qed.
End PipelineHeldMask.
