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
From Huma Require Import HumaDutSpecSnapshot HumaDutSpecSwitch HumaDutSpecPins.
Module SpecRestore.
Import StateNextMuxTree SpecSnapshot.
Lemma expand d st:ExMulMask.expand d st 238 mask.
Proof.
 intros e b V1.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) V1 V1) as V2.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) V2 V2) as V4.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) V4 V4) as V8.
 pose proof (join_value d st 8 8 _ _ _ _ ltac:(lia) ltac:(lia) V8 V8) as V16.
 pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) V16 V16) as V32.
 pose proof (join_value d st 32 32 _ _ _ _ ltac:(lia) ltac:(lia) V32 V32) as V64.
 pose proof (join_value d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) V64 V64) as V128.
 pose proof (join_value d st 2 4 _ _ _ _ ltac:(lia) ltac:(lia) V2 V4) as V6.
 pose proof (join_value d st 6 8 _ _ _ _ ltac:(lia) ltac:(lia) V6 V8) as V14.
 pose proof (join_value d st 14 32 _ _ _ _ ltac:(lia) ltac:(lia) V14 V32) as V46.
 pose proof (join_value d st 46 64 _ _ _ _ ltac:(lia) ltac:(lia) V46 V64) as V110.
 pose proof (join_value d st 110 128 _ _ _ _ ltac:(lia) ltac:(lia) V110 V128) as V238.
 destruct b;exact V238.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Let a:=word st (id addr).
Lemma address:good d st 5 (op addr) a.
Proof. exact (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto)). Qed.
Lemma compare k l : (k<32)%nat -> drives l 1 (sel k) ->
 PhysicalGuard.read d st (id l) (a =? Z.of_nat k).
Proof.
 intros K D. destruct address as [A R].
 apply (compute _ _ H _ _ _ _ _ _ D).
 destruct k as [|k].
 - cbn [sel]. unfold ev,RV.resize,RV.cast,not5;cbn [evalExpr];unfold ev in R; rewrite R.
   change (value 1 (Z.land ((Z.b2z ((a mod 2^5) =? 0) mod 2) mod 2) 1) = value 1 (Z.b2z (a =? 0))).
   rewrite (Z.mod_small _ _ A). destruct (a =? 0);reflexivity.
 - unfold sel,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
   set (n:=Z.of_nat (S k)).
   change (value 1 (Z.land ((Z.b2z ((a mod 2^5) =? (n mod 2^5)) mod 2) mod 2) 1)
          = value 1 (Z.b2z (a =? n))).
   rewrite (Z.mod_small n (2^5) ltac:(lia)), (Z.mod_small _ _ A).
   destruct (a =? n);reflexivity.
Qed.
Let v:=word st (id (slot (Z.to_nat a))).
Lemma combine l x y (u w:bool) :
 drives l 238 (VExprBinOp VBinBOr (op x) (op y)) ->
 good d st 238 (op x) (if u then v else 0) ->
 good d st 238 (op y) (if w then v else 0) ->
 good d st 238 (op l) (if u || w then v else 0).
Proof.
 intros D [X A] [Y B].
 assert (E:Z.lor (if u then v else 0) (if w then v else 0)=(if u || w then v else 0))
   by (destruct u,w;cbn;now rewrite ?Z.lor_diag,?Z.lor_0_r).
 rewrite <- E. split;[rewrite E;destruct u,w;assumption|].
 apply (compute _ _ H _ _ _ _ _ _ D).
 apply resize_same;[lia|rewrite E;destruct u,w;assumption|].
 unfold ev in *. cbn [evalExpr]. rewrite A,B.
 set (p:=if u then v else 0). set (q:=if w then v else 0).
 change (value 238 (Z.lor (p mod 2^238 mod 2^238) (q mod 2^238 mod 2^238)) = value 238 (Z.lor p q)).
 unfold p,q. now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma run tr:SpecSnapshot.wired (row_at cells) tr ->
 good d st 238 (op (root tr))
   (if existsb (fun k=>a =? Z.of_nat k) (indices tr) then v else 0).
Proof.
 induction tr as [o l k|o x X y Y].
 - intros (K & T & U & D).
   pose proof (compare _ _ K U) as C.
   pose (t:=ExMulMask.pin (id (slot k)) (ReadZero.page (slot k)) (idx (slot k)) 238).
   assert (P:ExMulMask.stage 238 mask o t (op l)).
   { split;[reflexivity|]. split;[|exact D].
     split;[lia|]. split;[exact T|reflexivity]. }
   pose proof (ExMulMask.masked d st H 238 mask o t (op l) (a =? Z.of_nat k) ltac:(lia) (expand _ _) P C) as V.
   cbn [indices existsb]. rewrite orb_false_r.
   destruct (a =? Z.of_nat k) eqn:J;[|exact V].
   apply Z.eqb_eq in J. unfold v. rewrite J,Nat2Z.id. exact V.
 - intros (D & L & R). cbn [indices]. rewrite existsb_app. exact (combine _ _ _ _ _ D (X L) (Y R)).
Qed.
Lemma lookup:SpecSnapshot.wired (row_at cells) path -> word st 219842=v.
Proof.
 intro P. pose proof (run path P) as K.
 assert (A:indices path=seq 0 32) by reflexivity.
 assert (B:0<=a<32) by exact (proj1 address).
 assert (Hit:existsb (fun k=>a =? Z.of_nat k) (seq 0 32)=true).
 { apply existsb_exists. exists (Z.to_nat a). split;[apply in_seq;lia|apply Z.eqb_eq;lia]. }
 rewrite A,Hit in K. exact (MatchFtqBus.same _ _ _ _ _ K).
Qed.
End Run.
End SpecRestore.
