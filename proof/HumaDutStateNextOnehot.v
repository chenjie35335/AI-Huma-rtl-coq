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
From Huma Require Import HumaDutStateNextGrant.
Module StateNextOnehot.
Import ExMulMask StateNextGrant.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma band l e f x y :
  drives l 8 (VExprBinOp VBinBAnd e f) ->
  good d st 8 e x -> good d st 8 f y ->
  word st (id l) = Z.land x y.
Proof.
  intros D [X B] [Y C].
  assert (M:Z.land x y mod 2^8=Z.land x y).
  { rewrite <- Z.land_ones,<- Z.land_assoc,Z.land_ones by lia. rewrite (Z.mod_small y _ Y). reflexivity. }
  assert (E:rd d st (id l) = value 8 (Z.land x y)).
  { apply (compute _ _ H _ _ _ _ _ _ D).
    apply Pack.resize_same;[lia|rewrite <- M;apply Z.mod_pos_bound;lia|].
    unfold ev. cbn [evalExpr]. fold (ev d st). rewrite B,C.
    change (value 8 (Z.land ((x mod 2^8) mod 2^8) ((y mod 2^8) mod 2^8)) = value 8 (Z.land x y)).
    now rewrite !(Z.mod_small _ _ X),!(Z.mod_small _ _ Y). }
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in E.
  unfold word. rewrite E. reflexivity.
Qed.
Lemma picked k i : (k<8)%nat -> took st k i=true ->
  Z.testbit (stock st k) (Z.of_nat i) = true.
Proof.
  intro K. destruct (wires k K) as (W & T & V & _ & D).
  pose proof (ExMulMask.payload _ _ H _ T) as G. rewrite W in G.
  unfold took,stock. rewrite (band _ _ _ _ _ D G (PhysicalPc.get _ _ H _ _ _ _ V)),Z.land_spec.
  now intros A%andb_true_iff; destruct A.
Qed.
Lemma next k i : (k<7)%nat -> (i<8)%nat ->
  Z.testbit (stock st (S k)) (Z.of_nat i) =
  (Z.testbit (stock st k) (Z.of_nat i) && negb (took st k i)).
Proof.
  intros K I. destruct (wires k ltac:(lia)) as (W & T & V & _ & D).
  destruct (clearers _ K) as [A B].
  pose proof (ExMulMask.payload _ _ H _ T) as G. rewrite W in G.
  pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as [_ E].
  set (x:=word st (id (granted (line k)))) in *.
  assert (C:rd d st (id (invert (line k))) = value 8 (255-x mod 2^8)).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    apply resize_same;[lia|pose proof (Z.mod_pos_bound x (2^8) ltac:(lia));lia|].
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in E. rewrite E.
    change (value 8 (255-Z.land ((x mod 2^8) mod 2^8) (Z.ones 8)) = value 8 (255-x mod 2^8)).
    rewrite Z.land_ones,!Z.mod_mod by lia. reflexivity. }
  change (stock st (S k)) with (word st (id (left (line k)))).
  rewrite (band _ _ _ _ (255-x mod 2^8) B G ltac:(split;[pose proof (Z.mod_pos_bound x (2^8) ltac:(lia));lia|exact C])).
  rewrite Z.land_spec,RobMask.inverted by lia. reflexivity.
Qed.
Theorem unique k l i :
  (k<8)%nat -> (l<8)%nat -> (i<8)%nat -> took st k i=true -> took st l i=true -> k=l.
Proof.
  assert (X:forall p q, (p<q<8)%nat -> (i<8)%nat -> took st p i=true ->
    Z.testbit (stock st q) (Z.of_nat i)=false).
  { intros p q. induction q as [|q IH];intros B I Q;[lia|].
    rewrite next by lia. destruct (Nat.eq_dec p q) as [->|Z].
    - now rewrite Q,andb_false_r.
    - now rewrite (IH ltac:(lia) I Q). }
  intros K L I P Q. destruct (Nat.lt_trichotomy k l) as [D|[D|D]];[|exact D|].
  - pose proof (X k l ltac:(lia) I P). pose proof (picked _ _ L Q). congruence.
  - pose proof (X l k ltac:(lia) I Q). pose proof (picked _ _ K P). congruence.
Qed.
End Circuit.
End StateNextOnehot.
