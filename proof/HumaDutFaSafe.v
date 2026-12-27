From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCredit HumaDutPtabCount.
From Huma Require Import HumaDutFaCount.
From Huma Require Import HumaDutFaFlow HumaDutPtabBound.
Module FaSafe.
Import FaCount PtabCredit FaFlow.
Lemma single d st : observed d st -> size st=1 -> r0 st=true -> flag st 168218=true -> flag st 158749=true.
Proof.
 intros H N A B.
 pose proof (proj2 (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto))) as X.
 pose proof (tap_bit _ _ H 168218 335 492 ltac:(vm_compute;auto)) as X168218.
 pose proof (tap_bit _ _ H 262162 867 352 ltac:(vm_compute;auto)) as X262162.
 pose proof (CsrIrq.land _ _ H 168219 339 846 168218 262162 _ _ ltac:(vm_compute;reflexivity) X168218 X262162) as X168219.
 unfold size in N. rewrite N in X. unfold r0 in A. rewrite A,B in X168219.
 assert (R:PhysicalGuard.read d st 158749 true).
 { apply (compute _ _ H 158749 1 343 684 (VExprBinOp VBinLe (node 260572)
      (join 5 1 (RV.lit 4 0) (node 168219))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,join,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold rd in X. unfold PhysicalGuard.read in X168219. rewrite X,X168219. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ R).
Qed.
Lemma bound d st : observed d st -> PtabCount.clear st=false ->
 Z.b2z (take st)+Z.b2z (drop st)<=size st.
Proof.
 intros H C. pose proof (proj1 (PhysicalPc.get _ _ H 260572 5 866 9 ltac:(vm_compute;auto))) as N.
 change (0<=size st<32) in N.
 pose proof (dropped _ _ H) as D.
 destruct (take st) eqn:T.
 - destruct (pop _ _ H T) as [[[_ K] V] _].
   rewrite D,C. destruct (flag st 168218) eqn:A,(r0 st) eqn:B;cbn [Z.b2z andb];try lia.
   rewrite (proj2 (Z.eqb_neq _ _) K). cbn [negb andb Z.b2z].
   assert (size st<>1) by (intro E;rewrite (single _ _ H E B A) in V;discriminate). lia.
 - destruct (drop st) eqn:Q;cbn [Z.b2z];[|lia].
   symmetry in D. apply andb_true_iff in D as [_ E]. rewrite negb_true_iff,Z.eqb_neq in E. lia.
Qed.
Lemma update d st : observed d st -> size st<=15 ->
 count st=(if PtabCount.clear st then 0 else size st-Z.b2z (drop st)-Z.b2z (take st))+Z.b2z (flag st 168251).
Proof.
 intros H U. unfold count. rewrite (issue _ _ H).
 pose proof (dropped _ _ H) as D. pose proof (pop _ _ H) as P.
 pose proof (bound _ _ H) as B.
 destruct (PtabCount.clear st) eqn:C.
 - rewrite andb_false_r in D. cbn in D.
   assert (T:take st=false) by (destruct (take st);[destruct (P eq_refl) as [[[E _] _] _];discriminate|reflexivity]).
   rewrite D,T. destruct (flag st 168251);reflexivity.
 - specialize (B eq_refl). pose proof (PtabBound.number (flag st 168251)).
   pose proof (PtabBound.number (take st)). pose proof (PtabBound.number (drop st)).
   rewrite Z.mod_small;lia.
Qed.
End FaSafe.
