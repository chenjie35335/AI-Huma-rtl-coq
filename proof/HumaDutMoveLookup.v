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
From Huma Require Import HumaDutMoveTree.
Module MoveLookup.
Import StateNextMuxTree MoveTree.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Variable i:nat.
Let a:=word st (id (addr i)).
Hypothesis Addr:good d st 6 (op (addr i)) a.
Lemma compare k l : (k<33)%nat -> drives l 1 (sel i k) ->
 PhysicalGuard.read d st (id l) (a =? Z.of_nat k).
Proof.
 intros K D. destruct Addr as [A R].
 apply (compute _ _ H _ _ _ _ _ _ D).
 destruct k as [|k].
 - cbn [sel]. unfold ev,RV.resize,RV.cast,not5;cbn [evalExpr];unfold ev in R; rewrite R.
   change (value 1 (Z.land ((Z.b2z ((a mod 2^6) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (a =? 0))).
   rewrite (Z.mod_small _ _ A). destruct (a =? 0);reflexivity.
 - unfold sel,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
   set (n:=Z.of_nat (S k)).
   change (value 1 (Z.land ((Z.b2z ((a mod 2^6) =? (n mod 2^6)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (a =? n))).
   rewrite (Z.mod_small n (2^6) ltac:(lia)), (Z.mod_small _ _ A).
   destruct (a =? n);reflexivity.
Qed.
Let v:=word st (id (slot (Z.to_nat a))).
Lemma combine l x y (u w:bool) :
 drives l 7 (VExprBinOp VBinBOr (op x) (op y)) ->
 good d st 7 (op x) (if u then v else 0) ->
 good d st 7 (op y) (if w then v else 0) ->
 good d st 7 (op l) (if u || w then v else 0).
Proof.
 intros D [X A] [Y B].
 assert (E:Z.lor (if u then v else 0) (if w then v else 0)=(if u || w then v else 0))
   by (destruct u,w;cbn;now rewrite ?Z.lor_diag,?Z.lor_0_r).
 rewrite <- E. split;[rewrite E;destruct u,w;assumption|].
 apply (compute _ _ H _ _ _ _ _ _ D).
 apply resize_same;[lia|rewrite E;destruct u,w;assumption|].
 unfold ev in *. cbn [evalExpr]. rewrite A,B.
 set (p:=if u then v else 0). set (q:=if w then v else 0).
 change (value 7 (Z.lor (p mod 2^7 mod 2^7) (q mod 2^7 mod 2^7)) = value 7 (Z.lor p q)).
 unfold p,q. now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma run tr:MoveTree.wired (row_at cells) i tr ->
 good d st 7 (op (root tr))
   (if existsb (fun k=>a =? Z.of_nat k) (indices tr) then v else 0).
Proof.
 induction tr as [o l k|o x X y Y].
 - intros (K & T & U & D).
   pose proof (compare _ _ K U) as C.
   pose proof (StateNextMerge.masked_pin _ _ H o (op (slot k)) (op l)
    (word st (id (slot k))) (a =? Z.of_nat k) D
    (PhysicalPc.get d st H _ _ _ _ T) C) as V.
   cbn [indices existsb]. rewrite orb_false_r.
   destruct (a =? Z.of_nat k) eqn:J;[|exact V].
   apply Z.eqb_eq in J. unfold v. rewrite J,Nat2Z.id. exact V.
 - intros (D & L & R). cbn [indices]. rewrite existsb_app. exact (combine _ _ _ _ _ D (X L) (Y R)).
Qed.
End Run.
End MoveLookup.
