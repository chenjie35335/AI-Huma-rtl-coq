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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutReclaim HumaDutMoveTree HumaDutMoveSample HumaDutMoveGate HumaDutMoveShape
 HumaDutCsrPathIqMovePins HumaDutCsrPathIqLimitProd HumaDutCsrPathIqHit HumaDutMatchTree HumaDutMatchExtract.
Import MatchTree CsrPathIqMovePins.
Module CsrPathIqMoveEmpty.
Lemma layout i:(i<8)%nat -> well (bundle i) /\ width_of_tree (bundle i)=8.
Proof.
 assert (A:(let rs:=MatchExtract.pages [102]%nat in forallb (fun i=>MatchExtract.ok rs (bundle i)) (seq 0 8))=true)
  by (vm_compute;reflexivity).
 intro I. split.
 - apply (MatchExtract.checked [102]%nat). cbv zeta in A.
   apply forallb_forall with (x:=i) in A;[exact A|apply in_seq;lia].
 - do 8 (destruct i;[reflexivity|]);lia.
Qed.
Lemma seek i j:(i<8)%nat -> (j<i)%nat ->
 MatchExtract.seek (bundle i) (Z.of_nat j) 1=Some (id (hit i j),0).
Proof.
 intros I J. do 8 (destruct i;[repeat first [solve [lia] | destruct j;[reflexivity|]]|]);lia.
Qed.

Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma cleared i:(i<8)%nat -> StateNextInput.elim st i=true -> flag st (id (ctrl i))=false.
Proof.
 intros I E. destruct (MoveGate.layout _ I) as (_&M&_).
 destruct (MoveGate.checked _ I) as (_&_&T13&T14&_&_&_&_&_&_&_&_&D0&D1&D2&_).
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D1
  (tap_bit _ _ H _ _ _ (width_of _ _ _ D2)) (tap_bit _ _ H _ _ _ T14)) as B.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D0 B (tap_bit _ _ H _ _ _ T13)) as U.
 pose proof (ReadRoute.bit_value _ _ _ _ U) as F. rewrite M in F. unfold StateNextInput.elim in E.
 rewrite E in F. symmetry in F. apply andb_prop in F as [F _]. apply andb_prop in F as [_ N].
 destruct (wires _ I) as (Neg&Out&_).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Out)) as X.
 assert (Y:PhysicalGuard.read d st (id (MoveGate.pin i 14)) (negb (flag st (id (ctrl i))))).
 { apply (compute _ _ H _ _ _ _ _ _ Neg). unfold reject,ev,RV.resize,RV.cast,op,node.
   cbn [evalExpr]. unfold PhysicalGuard.read in X. rewrite X.
   destruct (flag st (id (ctrl i)));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Y) in N. now apply negb_true_iff in N.
Qed.
Lemma empty i:(i<8)%nat -> StateNextInput.elim st i=true ->
 forall j,(j<i)%nat -> flag st (id (hit i j))=false.
Proof.
 intros I A j J. pose proof (cleared _ I A) as F.
 destruct (wires _ I) as (_&Any&K). destruct (K _ J) as [D _].
 destruct (layout _ I) as (W&U).
 pose proof (MatchExtract.extract st _ (Z.of_nat j) 1 _ _ W ltac:(lia) ltac:(lia) ltac:(lia) (seek _ _ I J)) as X.
 assert (Y:Z.testbit (contents st (bundle i)) (Z.of_nat j)=flag st (id (hit i j))).
 { rewrite <-Reclaim.extract by lia.
   change ((MatchExtract.cut (contents st (bundle i)) (Z.of_nat j) 1=?1)=flag st (id (hit i j))).
   rewrite X. unfold MatchExtract.cut. rewrite StqWrite.cut_zero,Z.mod_small by
     (try lia;exact (proj1 (PhysicalPc.get d st H _ _ _ _ (width_of _ _ _ D)))).
   reflexivity. }
 rewrite <- Y.
 set (z:=contents st (bundle i)).
 pose proof (MatchTree.evaluate _ _ _ H W) as G. rewrite U in G. fold z in G.
 pose proof G as [B Q]. change (0<=z<256) in B.
 assert (R:PhysicalGuard.read d st (id (ctrl i)) (negb (z =? 0))).
 { apply (compute _ _ H _ _ _ _ _ _ Any).
   unfold any,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
   change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
   rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity. }

 change (flag st (id (ctrl i))=false) in F. rewrite (ReadRoute.bit_value _ _ _ _ R) in F.
 apply negb_false_iff in F. apply Z.eqb_eq in F. rewrite F. apply Z.testbit_0_l.
Qed.

End Net.
End CsrPathIqMoveEmpty.
