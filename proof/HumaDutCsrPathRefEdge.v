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
From Huma Require Import HumaDutStateNextExclusive HumaDutResultCheck HumaDutResult.
From Huma Require Import HumaDutCsrPathFreeChoice HumaDutCsrPathSnapSelect.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextCount HumaDutStateNextCounter
 HumaDutStateNextBalance HumaDutStateNextCounterPort HumaDutStateNextReusedTag HumaDutStateNextPushIndex.
From Huma Require Import HumaDutCsrPathRefPins HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneCursor HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefSum.
Module CsrPathRefEdge.
Import CsrPathRefPins StateNextReusedTag StateNextCounterPort.
Definition refs st v i:=count st v+changes st true v i-changes st false v i.
Lemma current d st v:observed d st -> (v<128)%nat ->
 good d st 3 (op (ff v)) (count st (Z.of_nat v)).
Proof.
 intros H V. unfold op. rewrite (proj1 (CsrPathRefPins.wires _ V)).
 exact (good_tap _ _ H 3 _ ltac:(lia) (proj2 (StateNextCounter.fields (127-Z.of_nat v) ltac:(lia)))).
Qed.
Lemma next_value d st v:observed d st -> (v<128)%nat ->
 word st (id (sub v))=refs st (Z.of_nat v) 8 mod 256.
Proof.
 intros H V. destruct (CsrPathRefPins.wires _ V) as (_&_&_&D&E&_).
 pose proof (current _ _ _ H V) as X.
 pose proof (CsrPathRefSum.counted _ _ H _ V true 8 ltac:(lia)) as Y.
 pose proof (CsrPathRefSum.counted _ _ H _ V false 8 ltac:(lia)) as Z.
 pose proof (StateNextCount.widen d st 5 3 _ _ ltac:(lia) ltac:(lia) X) as X'.
 pose proof (StateNextCount.widen d st 4 4 _ _ ltac:(lia) ltac:(lia) Y) as Y'.
 pose proof (StateNextCount.widen d st 4 4 _ _ ltac:(lia) ltac:(lia) Z) as Z'.
 destruct X as [X _],Y as [Y _],Z as [Z _].
 pose proof (RobDispatch.plus d st H _ _ (count st (Z.of_nat v)) (changes st true (Z.of_nat v) 8) _ _ _ E
  (conj (ltac:(lia):0<=count st (Z.of_nat v)<2^8) X') (conj (ltac:(lia):0<=changes st true (Z.of_nat v) 8<2^8) Y')) as P.
 rewrite Z.mod_small in P by lia.
 pose proof (StateNextBalance.subtract _ _ H _ _ _ (changes st false (Z.of_nat v) 8) _ _ _ D P
   (conj (ltac:(lia):0<=changes st false (Z.of_nat v) 8<2^8) Z')) as G.
 exact (MatchFtqBus.same _ _ _ _ _ G).
Qed.
Lemma tick init env s j v:DutTrace.legal init env s (S j) -> (v<128)%nat ->
 count (fst(s(S j))) (Z.of_nat v)=
 if ExDivTrace.rst env j then refs (fst(s j)) (Z.of_nat v) 8 mod 8 else seed v.
Proof.
 intros L V. destruct (CsrPathRefPins.wires _ V) as (E&A&B&C&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 set (st:=fst(s j)) in *.
 assert (T:proper 3 (t (sub v) 8 0)) by (split;[exact (width_of _ _ _ C)|cbn [t offset size];lia]).
 assert (G:good d st 3 (RV.lit 3 (seed v)) (seed v)) by
   (unfold seed;destruct (Nat.ltb v 33);split;[lia|reflexivity|lia|reflexivity]).
 pose proof (LoadLogic.mux _ _ H _ _ _ 3 _ _ _ _ _ _ B ltac:(lia) R (good_tap _ _ H 3 _ ltac:(lia) T) G) as M.
 change (word (fst(s(S j))) (StateNextCounter.entry (127-Z.of_nat v))=if ExDivTrace.rst env j then refs st (Z.of_nat v) 8 mod 8 else seed v).
 rewrite <-E,(RobCursor.capture _ _ _ _ _ _ _ _ _ _ J U A (width_of _ _ _ B) ltac:(lia)).
 rewrite (MatchFtqBus.same _ _ _ _ _ M).
 change ((if ExDivTrace.rst env j then StqWrite.cut (word st (id (sub v))) 0 3 else seed v)=if ExDivTrace.rst env j then refs st (Z.of_nat v) 8 mod 8 else seed v).
 rewrite (next_value _ _ _ H V), StqWrite.cut_zero by lia.
 destruct (ExDivTrace.rst env j);[|reflexivity].
 symmetry. apply Znumtheory.Zmod_div_mod;[lia|lia|exists 32;reflexivity].
Qed.
End CsrPathRefEdge.
