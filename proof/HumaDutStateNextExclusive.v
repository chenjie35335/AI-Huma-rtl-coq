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
From Huma Require Import HumaDutStateNextOnehot HumaDutStateNextPriority HumaDutStateNextFree
 HumaDutStateNextArray HumaDutStateNextDepth HumaDutStateNextWindow.
Module StateNextExclusive.
Import ExMulMask StateNextGrant StateNextFree StateNextPriority.
Definition inverse k := nth k [
 L 174975 392 6; L 175071 415 11; L 175134 428 93; L 175196 445 891;
 L 175258 456 38; L 175322 470 678; L 175384 482 586; L 175446 501 108] none.
Lemma controls k : (k<8)%nat ->
  drives (inverse k) 8 (VExprUniOp VUniNeg (RV.resize 8 (expr (pool k)))) /\
  drives (candidate (line k)) 8 (VExprBinOp VBinAdd (op (inverse k)) (RV.lit 8 1)).
Proof. do 8 (destruct k;[intro;vm_compute;split;reflexivity|]);lia. Qed.
Lemma cert : forallb (fun z =>
  forallb (fun i => let b:=firstbit (Z.of_nat z) in
  negb (Z.testbit b (Z.of_nat i)) || (b =? 2^Z.of_nat i)) (seq 0 8)) (seq 0 256) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma first_slot z i : 0<=z<256 -> (i<8)%nat ->
  Z.testbit (firstbit z) (Z.of_nat i)=true -> firstbit z=2^Z.of_nat i.
Proof.
  intros B I E. pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat z) ltac:(apply in_seq;lia)) as C.
  pose proof (proj1 (forallb_forall _ _) C i ltac:(apply in_seq;lia)) as T.
  cbv zeta in T. rewrite Z2Nat.id,E in T by lia. exact (proj1 (Z.eqb_eq _ _) T).
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma vector k : (k<8)%nat ->
  0<=stock st k<256 /\ word st (id (granted (line k)))=firstbit (stock st k).
Proof.
  intro K. destruct (wires k K) as (W & T & _ & _ & D).
  destruct (controls _ K) as [Inv Inc].
  pose proof (ExMulMask.payload _ _ H _ T) as G. rewrite W in G.
  set (z:=stock st k). change (good d st 8 (expr (pool k)) z) in G.
  pose proof G as [B Q]. change (0<=z<256) in B.
  assert (I : ev d st (op (inverse k)) = value 8 (255-z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inv).
    apply resize_same;[lia|change (0<=255-z<256);lia|].
    pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
    unfold ev in *. cbn [evalExpr]. now rewrite V. }
  assert (A : ev d st (op (candidate (line k))) = value 8 (inc z)).
  { apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite I.
    change (value 8 (Z.land (((255-z) mod 256 + 1) mod 256 mod 256) 255) = value 8 (inc z)).
    rewrite (Z.mod_small (255-z) 256 ltac:(lia)),Zmod_mod.
    change (value 8 (Z.land (inc z) (Z.ones 8)) = value 8 (inc z)).
    unfold inc. rewrite Z.land_ones by lia. now rewrite Zmod_mod. }
  split;[exact B|]. apply (StateNextOnehot.band _ _ H _ _ _ _ _ D G).
  split;[apply Z.mod_pos_bound;lia|exact A].
Qed.
Theorem same_rank k i j :
  (k<8)%nat -> (i<8)%nat -> (j<8)%nat -> took st k i=true -> took st k j=true -> i=j.
Proof.
  intros K I J. destruct (vector _ K) as [B E]. unfold took. rewrite E.
  intros A C. pose proof (first_slot _ _ B I A) as X. pose proof (first_slot _ _ B J C) as Y.
  rewrite X in Y. apply Z.pow_inj_r in Y;lia.
Qed.
(* A same-cycle tag collision between lanes requires two different
   positions in the current pool to contain identical tags. *)
Theorem duplicate i j a k l : (i<8)%nat -> (j<8)%nat -> i<>j ->
  grant st i a k -> grant st j a l ->
  StateNextWindow.address st k <> StateNextWindow.address st l /\
  StateNextArray.data st (StateNextWindow.address st k)=StateNextArray.data st (StateNextWindow.address st l).
Proof.
  intros I J N (K & _ & A & _ & X) (L & _ & B & _ & Y).
  split;[|congruence]. intro E. apply N.
  unfold StateNextWindow.address in E.
  pose proof (Z.div_mod (StateNextWindow.head st+Z.of_nat k) 128 ltac:(lia)).
  pose proof (Z.div_mod (StateNextWindow.head st+Z.of_nat l) 128 ltac:(lia)).
  assert (k=l) by lia. subst. exact (same_rank _ _ _ L I J A B).
Qed.
End Circuit.
End StateNextExclusive.
