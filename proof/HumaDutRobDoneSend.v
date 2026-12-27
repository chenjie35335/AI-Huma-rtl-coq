From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneEnqueue HumaDutRobDoneFree
 HumaDutRobDoneOffers HumaDutRobDoneAllocation HumaDutRobDoneDispatch.
Module RobSend.
Import RobTally RobFree RobOffers.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma enable : flag st 58665=negb (Done.count st =? 128).
Proof.
  destruct (Done.count_value _ _ H) as [X A].
  assert (Q:PhysicalGuard.read d st 58665 (negb (Done.count st =? 128))).
  { apply (compute _ _ H 58665 1 8 987 (VExprBinOp VBinNEq (node 256600) (RV.lit 8 128))
      _ ltac:(vm_compute;reflexivity)). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
    unfold ev in A. rewrite A.
    change (value 1 (Z.land ((Z.b2z (negb (Done.count st mod 2^8 =? 128)) mod 2) mod 2) 1)
      = value 1 (Z.b2z (negb (Done.count st =? 128)))).
    rewrite (Z.mod_small _ _ X). destruct (_ =? _);reflexivity. }
  exact (ReadRoute.bit_value _ _ _ _ Q).
Qed.
Lemma ready i : (i<8)%nat -> flag st (nth i send 0)=true -> flag st 58665=true.
Proof.
  intros I S. assert (T:implies_one d st (nth i send 0) (permits st i)).
  { do 8 (destruct i;[first [exact (lane0 d st H)|exact (lane1 d st H)|exact (lane2 d st H)|exact (lane3 d st H)|exact (lane4 d st H)|exact (lane5 d st H)|exact (lane6 d st H)|exact (lane7 d st H)]|]);lia. }
  destruct T as [x [A X]]. rewrite (ReadRoute.bit_value _ _ _ _ A) in S.
  pose proof (proj2 (X S)) as R. apply Z.ltb_lt in R.
  unfold free in R. rewrite enable,negb_true_iff,Z.eqb_neq. intro E. rewrite E in R.
  change (tally (offer st) i<0) in R. pose proof (range (offer st) i). lia.
Qed.
Lemma accept i : (i<8)%nat -> (RobEnqueue.active st i <-> flag st (nth i send 0)=true).
Proof.
  intro I. unfold RobEnqueue.active,take. rewrite andb_true_iff.
  split;[tauto|intro S;exact (conj I (conj S (ready i I S)))].
Qed.
End Circuit.
End RobSend.
