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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput HumaDutRobMask HumaDutExMulMask.
From Huma Require Import HumaDutStateNextGrant HumaDutWbRobMask.
From Huma Require Import HumaDutStateNextMuxTree HumaDutStateNextOnehot HumaDutStateNextMerge
 HumaDutStateNextMap HumaDutTrapLogic HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutStateNextPriority HumaDutStateNextChoose HumaDutMoveTree.
From Huma Require Import HumaDutSpecMap.
Module SpecChoose.
Import StateNextMap StateNextStep StateNextPriority SpecMap.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma request_bit x i : SpecMap.checked x -> (i<8)%nat ->
 ev d st (op (atn (requests x) i)) = value 1 (reqbit (SpecMap.hit st (arch x)) i).
Proof.
 intros [_ [B [L _]]] I. destruct (use_all _ _ L _ I) as [C [D _]].
 destruct (SpecMap.ports _ I) as [E A].
 destruct (PhysicalPc.get d st H _ _ _ _ A) as [R T].
 set (v:=word st (id (SpecMap.dest i))) in *.
 assert (X:ev d st (op (atn (compares x) i))=value 1 (Z.b2z (v =? arch x))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold SpecMap.eqn. destruct (arch x =? 0) eqn:Z.
   - apply Z.eqb_eq in Z. rewrite Z.
     unfold ev,RV.resize,RV.cast,not5,op,node;cbn [evalExpr].
     fold (rd d st (id (SpecMap.dest i))). unfold ev,node in T. cbn [evalExpr] in T. rewrite T.
     change (value 1 (Z.land ((Z.b2z ((v mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (v =? 0))).
     rewrite (Z.mod_small _ _ R). destruct (v =? 0);reflexivity.
   - unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits].
     fold (rd d st (id (SpecMap.dest i))). unfold ev,node in T. cbn [evalExpr] in T. rewrite T.
     change (value 1 (Z.land ((Z.b2z (v mod 2^6 =? arch x mod 2^6) mod 2) mod 2) 1) =
      value 1 (Z.b2z (v =? arch x))).
     rewrite (Z.mod_small _ _ R), (Z.mod_small (arch x) (2^6) ltac:(lia)). destruct (v =? arch x);reflexivity. }
 exact (TrapLogic.band d st H _ _ _ _ _ _ _ D (tap_bit d st H _ _ _ E) X).
Qed.
Lemma request_value x : SpecMap.checked x ->
  ev d st (request x) = value 8 (req (SpecMap.hit st (arch x))).
Proof.
  intro V.
  assert (Eq : request x = tree 1
    (op (atn (requests x) 0)) (op (atn (requests x) 1))
    (op (atn (requests x) 2)) (op (atn (requests x) 3))
    (op (atn (requests x) 4)) (op (atn (requests x) 5))
    (op (atn (requests x) 6)) (op (atn (requests x) 7))).
  { unfold request. pose proof (proj1 V) as N. revert N. generalize (requests x).
    intros l. do 8 (destruct l as [|? l];[discriminate|]). destruct l;[reflexivity|discriminate]. }
  rewrite Eq. unfold tree,req,two.
  assert (P := request_bit x).
  refine (evaluate_join d st 4 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 2 _ _ _ _ ltac:(lia) _ _);
   refine (evaluate_join d st 1 _ _ _ _ ltac:(lia) _ _);
   apply P;first [exact V|lia].
Qed.

Lemma choose z x : SpecMap.checked x -> ev d st (request x) = value 8 z -> 0<=z<256 ->
  ev d st (op (lowest x)) = value 8 (firstbit z) /\
  ev d st (op (active x)) = value 1 (Z.b2z (negb (z =? 0))).
Proof.
  intros [_ [_ [_ [Inv [Inc [Low [Any _]]]]]]] Q B.
  assert (I : ev d st (op (inverted x)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as T.
    unfold ev in *. cbn [evalExpr]. now rewrite T. }
  assert (A : ev d st (op (incremented x)) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  split.
  - apply (compute _ _ H _ _ _ _ _ _ Low).
    unfold ev,land,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q,A.
    change (value 8 (Z.land ((Z.land (z mod 256 mod 256) (inc z mod 256 mod 256)) mod 256 mod 256) (Z.ones 8)) =
            value 8 (firstbit z)).
    unfold firstbit,inc. rewrite Z.land_ones by lia. change (2^8) with 256.
    rewrite !Zmod_mod, (Z.mod_small _ _ B).
    replace 256 with (2^8) by reflexivity.
    rewrite <- Z.land_ones, <- Z.land_assoc, Z.land_ones by lia. now rewrite Zmod_mod.
  - apply (compute _ _ H _ _ _ _ _ _ Any).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Q.
    change (value 1 (Z.land ((Z.b2z (negb (z mod 256 =? 0)) mod 2) mod 2) 1) =
      value 1 (Z.b2z (negb (z =? 0)))).
    rewrite (Z.mod_small _ _ B). destruct (z =? 0);reflexivity.
Qed.
End Run.
End SpecChoose.

