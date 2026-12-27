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
From Huma Require Import HumaDutCsrPathIqMoveEmpty.
Module CsrPathIqMoveDisjoint.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma index j:(j<7)%nat -> ev d st (tap_expr 1 (Tap 169648 7 (Some (Z.of_nat j)) 15 80))=
 value 1 (Z.b2z (CsrPathIqLimitProd.producer st j)).
Proof.
 intro J. assert (P:proper 1 (Tap 169648 7 (Some (Z.of_nat j)) 15 80)).
 { split;[exact (width_of _ _ _ CsrPathIqLimitProd.circuit)|cbn [offset size];lia]. }
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [R W].
 change (0<=bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)<2) in R.
 unfold CsrPathIqLimitProd.producer. rewrite <- Reclaim.extract by lia. rewrite W.
 change (value 1 (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1))=
   value 1 (Z.b2z (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)=?1))).
 destruct (Z.eq_dec (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)) 1) as [->|X];[reflexivity|].
 replace (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)) with 0 by lia. reflexivity.
Qed.
Lemma prior i j:(i<8)%nat -> StateNextInput.elim st i=true ->
 (j<i)%nat -> SpecMap.hit st (word st (id (MoveTree.addr i))) j=false.
Proof.
 intros I A J. destruct (SpecMap.hit st _ j) eqn:E;[exfalso|reflexivity].
 destruct (wires _ I) as (_&_&K). destruct (K j J) as (D&B&V&N).
 pose proof (CsrPathIqMoveEmpty.empty _ _ H _ I A _ J) as Off.
 pose proof (CsrPathIqLimitProd.hit _ _ H j _ ltac:(lia) E) as P.
 pose proof (index j ltac:(lia)) as T. rewrite P in T.
 destruct (CsrPathIqHit.launch _ _ j _ H ltac:(lia) E) as (_&_&X&_).
 pose proof (CsrPathFreeReq.invert _ _ _ _ H N (proj1 (StateNextInput.ports_ok j ltac:(lia))) X) as Y.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ true true V T Y) as G.
 assert (U:atwidth (MoveTree.addr i) 6) by (do 8 (destruct i;[vm_compute;auto|]);lia).
 destruct (PhysicalPc.get _ _ H _ _ _ _ U) as [Q S0].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (proj2 (SpecMap.ports j ltac:(lia)))) as [R S1].
 unfold SpecMap.hit in E. apply andb_prop in E as [_ E]. apply Z.eqb_eq in E.
 assert (Z0:PhysicalGuard.read d st (id (cmp i j)) true).
 { apply (compute _ _ H _ _ _ _ _ _ B).
   unfold same,ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in S0,S1.
   rewrite S1,S0,E. change (value 1 (Z.land ((Z.b2z ((word st (id (MoveTree.addr i)) mod 64)=?
      (word st (id (MoveTree.addr i)) mod 64)) mod 2) mod 2) 1)=value 1 1).
   rewrite Z.eqb_refl. reflexivity. }
 pose proof (ReadRoute.bit_value _ _ _ _ (TrapLogic.band _ _ H _ _ _ _ _ _ _ D G Z0)) as K0.
 rewrite K0 in Off. discriminate.
Qed.
End Net.
End CsrPathIqMoveDisjoint.
