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
Module StateNextMux.
Import StateNextGrant StateNextMuxTree.
Definition candidate_value st i a := a=0 \/ exists k, (k<8)%nat /\ took st k i=true /\
    flag st (id (available (line k)))=true /\ a=tag st k.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma admitted i k s :
  (i<8)%nat -> (k<8)%nat ->
  drives s 1 (VExprBinOp VBinBAnd (tap_expr 1 (part k i)) (op (available (line k)))) ->
  PhysicalGuard.read d st (id s) (took st k i && flag st (id (available (line k)))).
Proof.
  intros I K D. destruct (wires _ K) as (_&_&_&V&A).
  assert (P:proper 1 (part k i)) by (split;[exact (width_of _ _ _ A)|cbn [part t offset size];lia]).
  pose proof (good_tap d st H 1 _ ltac:(lia) P) as [B X].
  apply (TrapLogic.band d st H _ _ _ _ _ _ _ D); [|exact (tap_bit d st H _ _ _ V)].
  unfold took. rewrite <- Reclaim.extract by lia.
  change (ev d st (tap_expr 1 (part k i)) = value 1 (Z.b2z (pick st 1 (part k i) =? 1))).
  rewrite X. destruct (bool1 _ B) as [b E]. rewrite E. destruct b;reflexivity.
Qed.
Lemma merge i l a b x y :
  drives l 7 (VExprBinOp VBinBOr (op a) (op b)) ->
  good d st 7 (op a) x -> good d st 7 (op b) y ->
  (i<8)%nat -> candidate_value st i x -> candidate_value st i y ->
  good d st 7 (op l) (Z.lor x y) /\ candidate_value st i (Z.lor x y).
Proof.
  intros D [X A] [Y B] I U V.
  assert (E:Z.lor x y=x \/ Z.lor x y=y).
  { destruct U as [->|(k & K & T & _ & ->)];[now right|].
    destruct V as [->|(m & M & S & _ & ->)];[left;apply Z.lor_0_r|].
    rewrite (StateNextOnehot.unique d st H k m i K M I T S). left;apply Z.lor_diag. }
  split; [|destruct E as [->| ->];assumption].
  split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
  apply resize_same;[lia|lia|].
  unfold ev in *. cbn [evalExpr]. rewrite A,B.
  change (value 7 (Z.lor (x mod 2^7 mod 2^7) (y mod 2^7 mod 2^7)) = value 7 (Z.lor x y)).
  now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma run i tr : (i<8)%nat -> checked (row_at cells) i tr ->
  exists x, good d st 7 (op (root tr)) x /\ candidate_value st i x.
Proof.
  intro I. induction tr as [o s k|o a X b Y].
  - intros (K & T & U & D).
    pose proof (admitted _ _ _ I K U) as E.
    pose proof (StateNextMerge.masked_pin _ _ H o (op (window k)) (op s) (tag st k) (took st k i && flag st (id (available (line k)))) D
      (PhysicalPc.get d st H (id (window k)) 7 (ReadZero.page (window k)) (idx (window k)) T) E) as Z.
    eexists. split;[exact Z|]. destruct (took st k i && flag st (id (available (line k)))) eqn:V;[|now left].
    apply andb_true_iff in V. right. exists k. destruct V. repeat split;auto.
  - intros (D & L & R). destruct (X L) as (x & A & V). destruct (Y R) as (y & B & U).
    exists (Z.lor x y). exact (merge _ _ _ _ _ _ D A B I V U).
Qed.
Theorem allocated i : (i<8)%nat -> candidate_value st i (StateNextInput.alloc st i).
Proof.
  intro I. destruct (correct i I) as [Q R]. destruct (run i _ I R) as (x & A & V).
  unfold StateNextInput.alloc. rewrite <- Q,(MatchFtqBus.same _ _ _ _ _ A). exact V.
Qed.
End Circuit.
End StateNextMux.
