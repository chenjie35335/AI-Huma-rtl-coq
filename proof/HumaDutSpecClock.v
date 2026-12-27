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
From Huma Require Import HumaDutSpecSnapshot.
From Huma Require Import HumaDutMoveSample HumaDutMatchDecodeBus HumaDutMatchFtqLogic.
From Huma Require Import HumaDutSpecRegister.
Import SpecRegister.
From Huma Require Import HumaDutSpecUnused.
Module SpecClock.
Import SpecSnapshot SpecRegister.
Definition old st i:=word st (id (slot i)).
Definition next st i := if flag st (id (enable (row i))) then word st (id (payload (row i))) else old st i.
Lemma tick start env s j i:
 DutTrace.legal start env s (S j) -> (i<32)%nat -> SpecRegister.wired i ->
 old (fst (s (S j))) i=if MatchDecodeBus.powered (env j) then next (fst (s j)) i else 0.
Proof.
 intros L I (FF&Out&Inr&W&B&V&Old).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [A U]].
 pose proof (Capture.capture _ _ _ A U _ _ _ FF) as Q.
 set (st:=fst (s j)). set (z:=row i) in *.
 change (old (fst (s (S j))) i=word st (id (din z))) in Q. rewrite Q.
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
 destruct (Y _ _ _ Retire.reset_row) as [b [N R]].
 assert (Reset:PhysicalGuard.read d st 2 (MatchDecodeBus.powered (env j))).
 { change (0<=b<2) in N. change (sfind 2 (env j)=value 1 b) in R.
   unfold MatchDecodeBus.powered,flag,word. rewrite R.
   pose proof (eq_trans (X _ _ _ Retire.reset_row) R) as T.
   assert (b=0 \/ b=1) as [->| ->] by lia;exact T. }
 pose proof (SpecUnused.check _ I) as Z.
 destruct (Y _ _ _ Z) as [u [J K]].
 assert (T:good d st 238 (node (unused z)) u) by exact (conj J (eq_trans (X _ _ _ Z) K)).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ W ltac:(lia)
   (tap_bit _ _ H _ _ _ B) (PhysicalPc.get d st H _ _ _ _ V) (PhysicalPc.get d st H _ _ _ _ Old)) as M.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ Inr ltac:(lia) Reset M T) as G.
 rewrite (MatchDecodeBus.mask d st _ _ _ _ _ _ _ H Reset Out ltac:(lia) G).
 destruct (MatchDecodeBus.powered (env j));reflexivity.
Qed.
End SpecClock.
