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
From Huma Require Import HumaDutSpecZero HumaDutSpecFlush HumaDutSpecTimeline HumaDutSpecCheckpoint
 HumaDutSpecAnchor HumaDutSpecMap HumaDutSpecLast HumaDutWbRobRetained.
From Huma Require Import HumaDutSpecBank0 HumaDutSpecChoose HumaDutSpecRegister HumaDutSpecRestore HumaDutSpecSnapshot HumaDutSpecClock HumaDutMoveSample HumaDutGprPermitPins HumaDutStateNextPriority.
Import StateNextMap MatchTree.
From Huma Require Import HumaDutSpecSavePins.
Import SpecSavePins.
From Huma Require Import HumaDutSpecSaveWires HumaDutSpecSavePort.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutCsrPathFreeChoice.
Module CsrPathFreePayload.
Import CsrPathFreeChoice.
Section Data.
Variables d st:State.
Hypothesis H:observed d st.
Definition chosen q i:= if selected st q i then contents st (bus i) else 0.
Lemma mask l e a x:drives l 238 (land e (SpecSnapshot.mask (tap_expr 1 a))) ->
 proper 1 a -> good d st 238 e x -> good d st 238 (op l) (if pick st 1 a =? 1 then x else 0).
Proof.
 intros D A [X V]. set (b:=pick st 1 a =? 1).
 pose proof (SpecRestore.expand d st _ b (RobFlags.bit_at _ _ H _ A)) as E.

 assert (B:0<=(if b then x else 0)<2^238) by (destruct b;[exact X|split;[lia|apply Z.pow_pos_nonneg;lia]]).
 split;[exact B|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 apply resize_same;[lia|exact B|].
 unfold ev,land. cbn [evalExpr]. fold (ev d st). rewrite V,E.
 change (Sret (HMapBits (szBAnd (Build_SZ x 238 false) (Build_SZ (if b then 2^238-1 else 0) 238 false))) =
  value 238 (if b then x else 0)).
 destruct b;[rewrite (Pack.mask 238 x ltac:(lia) X);reflexivity|].
 unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma combine l a b x y:drives l 238 (lor a b) -> good d st 238 a x -> good d st 238 b y -> good d st 238 (op l) (Z.lor x y).
Proof.
 intros D [X V] [Y W].
 assert (B:0<=Z.lor x y<2^238).
 { apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);[exact Z.lor_spec|reflexivity|lia|exact X|exact Y]. }
 split;[exact B|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 apply resize_same;[lia|exact B|]. unfold ev,lor in *. cbn [evalExpr]. rewrite V,W.
 change (value 238 (Z.lor (x mod 2^238 mod 2^238) (y mod 2^238 mod 2^238)) = value 238 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Lemma payload q:(q<32)%nat ->
 let x:=word st (id (SpecRegister.payload (SpecRegister.row q))) in
 x=0 \/ exists i,(i<8)%nat /\ selected st q i=true /\ x=contents st (bus i).
Proof.
 intros Q x. destruct (SpecSaveWires.checked _ Q) as (R&A&B&C).
 assert (F:forall i,(i<8)%nat -> good d st 238 (op (leaf q i)) (chosen q i)).
 { intros i I. destruct (SpecSaveWires.data i I) as (W&U&S).
   pose proof (evaluate _ _ _ H W) as G. rewrite U in G.
   refine (mask _ _ _ _ (B _ I) _ G).
   unfold proper,gate. split;[exact A|]. cbn [t offset size]. lia. }
 assert (P:forall i,(i<8)%nat -> exists v,good d st 238 (op (acc q i)) v /\
   (v=0 \/ exists j,(j<=i)%nat /\ selected st q j=true /\ v=contents st (bus j))).
 { induction i as [|i IH]; intro I.
   - exists (chosen q O). split;[exact (F O I)|]. unfold chosen.
     destruct (selected st q O) eqn:Y;[right;exists O;auto|left;reflexivity].
   - destruct (IH ltac:(lia)) as (v&G&E). eexists. split.
     + exact (combine _ _ _ _ _ (C i ltac:(lia)) G (F _ I)).
     + unfold chosen. destruct (selected st q (S i)) eqn:Y.
       * right. exists (S i). split;[lia|]. split;[exact Y|].
         destruct E as [->|(j&J&U&T)];[apply Z.lor_0_l|].
         pose proof (CsrPathFreeChoice.unique _ _ H q (S i) j Q I ltac:(lia) Y U). lia.
       * rewrite Z.lor_0_r. destruct E as [->|(j&J&U&T)];[left;reflexivity|].
         right. exists j. split;[lia|auto]. }
 destruct (P 7%nat ltac:(lia)) as (v&G&E). unfold x. rewrite <-R,(MatchFtqBus.same _ _ _ _ _ G).
 destruct E as [->|(j&J&U&T)];[left;reflexivity|]. right. exists j. split;[lia|auto].
Qed.
End Data.
End CsrPathFreePayload.
