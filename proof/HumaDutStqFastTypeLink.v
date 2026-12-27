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
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
Module StqFastTypeLink.
Definition kind z := StqWrite.cut z 109 5.
Lemma allocation st n : (n<128)%nat ->
 SqNextUpdate.fire st (SqNextAlloc.route (n mod 8) (n/8)) = WbRobEdge.replaced st n.
Proof.
 intro N. assert (C:forallb (fun a =>
 Stq.id (SqNextAlloc.fresh (SqNextAlloc.route (a mod 8) (a/8))) =?
 ReadZero.id (WbRobRest.alloc (WbRobEdge.entry a))) (seq 0 128) = true)
 by (vm_compute;reflexivity).
 apply forallb_forall with (x:=n) in C;[|apply in_seq;lia].
 apply Z.eqb_eq in C. unfold SqNextUpdate.fire,StqWrite.flag_of,WbRobEdge.replaced,WbRobCapture.reuse.
 now rewrite C.
Qed.
Lemma bounded z : kind z mod 32 = kind z.
Proof.
 unfold kind,StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
 apply Z.mod_mod. discriminate.
Qed.
Lemma packet start env snapshots j n :
 DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
 fst (SqNextReplay.replay snapshots (S j) (n mod 8) (n/8)) =
 kind (GprOrigin.replay snapshots (S j) n).
Proof.
 induction j as [|j IH];intros L N.
 - cbn [SqNextReplay.replay]. unfold SqNextUpdate.running.
   rewrite (GprOrigin.first _ _ _ (DutEdge.previous _ _ _ _ L)). reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   change (fst (if SqNextUpdate.running (fst (snapshots (S j))) then
       if SqNextUpdate.fire (fst (snapshots (S j))) (SqNextAlloc.route (n mod 8) (n/8))
       then (SqNextReplay.imported snapshots (S j) (n mod 8),0)
       else (fst (SqNextReplay.replay snapshots (S j) (n mod 8) (n/8)) mod 32,
         StqWrite.cut (word (fst (snapshots (S j))) (Stq.id (SqNextAlloc.ev6
            (SqNextAlloc.route (n mod 8) (n/8))))) 0 1)
     else (0,0)) = kind (if SqNextUpdate.running (fst (snapshots (S j))) then
         if WbRobEdge.replaced (fst (snapshots (S j))) n then GprOrigin.packet_at snapshots j n
         else GprOrigin.replay snapshots (S j) n else 0)).
   rewrite (allocation _ _ N). destruct (SqNextUpdate.running _);[|reflexivity].
   destruct (WbRobEdge.replaced _ _).
   + cbn [SqNextReplay.imported]. unfold SqNextDispatch.early_kind,GprOrigin.packet_at,WbRobOrigin.choice.
     unfold SqNextDispatch.bank,MatchPath.route.
     destruct (MatchMux.chosen _ _);reflexivity.
   + cbn [fst]. rewrite (IH P N). apply bounded.
Qed.
Theorem selected start env snapshots j i :
 DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
 fst (SqNextReplay.selected snapshots (S j) i) = kind (GprOrigin.source snapshots (S j) i).
Proof.
 intros L I. apply (packet _ _ _ _ _ L).
 exact (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)).
Qed.
End StqFastTypeLink.
