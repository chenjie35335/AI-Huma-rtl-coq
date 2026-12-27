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
From Huma Require Import HumaDutResult HumaDutResultCheck HumaDutCsrPathOldLaunch.
From Huma Require Import HumaDutCsrPathSnapPins HumaDutStateNextExclusive.
From Huma Require Import HumaDutCsrPathSnapSelect HumaDutGprPositiveBit.
From Huma Require Import HumaDutCsrPathSnapMerge HumaDutCsrPathOldMaintain
 HumaDutCsrPathOldLookup HumaDutSpecPins.
Module CsrPathSnapBus.
Import CsrPathSnapPins CsrPathOldMaintain.
Definition slot_no i:=(8-lanes i)%nat.
Definition check i:=
 match MatchExtract.seek (SpecSavePins.bus (slot_no i)) (7*Z.of_nat (rowno i)) 7 with
 | Some (k,0)=>k=?id (saved i)
 | _=>false end.
Lemma cert:forallb check (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pick_tag i:(i<256)%nat ->
 MatchExtract.seek (SpecSavePins.bus (slot_no i)) (7*Z.of_nat (rowno i)) 7=Some (id (saved i),0).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) cert i ltac:(apply in_seq;lia)) as C.
 unfold check in C. destruct (MatchExtract.seek _ _ _) as [[k [|p|p]]|];try discriminate.
 apply Z.eqb_eq in C. now rewrite C.
Qed.
Lemma valid init env s j i:DutTrace.legal init env s (S j) -> (i<256)%nat ->
 let st:=fst(s (S j)) in sound st -> healthy st ->
 MatchExtract.cut (contents st (SpecSavePins.bus (slot_no i))) (7*Z.of_nat (rowno i)) 7<>0.
Proof.
 intros L I st B A. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (CsrPathSnapSelect.size _ I) as U.
 assert (R:(0<rowno i<33)%nat) by (unfold rowno;pose proof (Nat.mod_upper_bound i 32 ltac:(lia));lia).
 destruct (CsrPathSnapPins.wires _ I) as (D&_&_&_&C&_&_&G).
 destruct (SpecSaveWires.data (slot_no i) ltac:(unfold slot_no;lia)) as (W&Z&_).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as O.
 rewrite (MatchExtract.full _ _ _ (7*Z.of_nat (rowno i)) 7 _ H W ltac:(lia) ltac:(lia) ltac:(lia) (pick_tag _ I) (proj1 O)).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ C))
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (G 6%nat ltac:(lia))))
   (PhysicalPc.get _ _ H _ _ _ _ (SpecPins.previous (rowno i) ltac:(lia)))) as M.
 rewrite (MatchFtqBus.same _ _ _ _ _ M).
 destruct (flag st (id (control i))) eqn:T.
 - destruct (CsrPathSnapMerge.source _ _ _ H I T) as (m&P&E&Y).
   change (word st (id (sum i 7))<>0). rewrite Y. exact (allocated _ _ _ _ m L ltac:(lia) B A E).
 - specialize (B (Z.of_nat (rowno i)) ltac:(lia)). unfold CsrPathOldLookup.mapped in B.
   rewrite Nat2Z.id in B. exact B.
Qed.
Theorem tag init env s j m r:DutTrace.legal init env s (S j) -> (m<8)%nat -> 0<r<33 ->
 let st:=fst(s (S j)) in sound st -> healthy st ->
 MatchExtract.cut (contents st (SpecSavePins.bus m)) (7*r) 7<>0.
Proof.
 intros L M R st B A. set (i:=(Z.to_nat r-1+(7-m)*32)%nat).
 pose proof (valid _ _ _ _ i L ltac:(unfold i;lia) B A) as P.
 assert (E:slot_no i=m).
 { unfold slot_no,lanes,i. rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. lia. }
 assert (N:Z.of_nat (rowno i)=r).
 { unfold rowno,i. rewrite Nat.mod_add by lia. rewrite Nat.mod_small by lia. lia. }
 rewrite E,N in P. exact P.
Qed.
End CsrPathSnapBus.
