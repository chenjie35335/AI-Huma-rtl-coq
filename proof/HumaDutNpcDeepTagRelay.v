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
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutMatchRoutes
 HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.





From Huma Require Import HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup HumaDutRdDecode HumaDutNoWrite
 HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprOriginCommit HumaDutFetchLine HumaDutExLoadReplay HumaDutChecker
 HumaDutCapture0.
From Huma Require Import HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit HumaDutGprData
 HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutStqFastTypeRetire HumaDutLdEnable HumaDutLdStep HumaDutRdStep
 HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution HumaDutWbRobTransition
 HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero HumaDutWbRobExclusive HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutWbRob HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer
 HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutRobDoneOffers.
From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutMatchPipeEdge HumaDutRobDoneHead HumaDutNpcDeepLaunch
 HumaDutNpcNextOrigin.
From Huma Require Import HumaDutRobDoneSend.

From Huma Require Import HumaDutRobDoneDispatch HumaDutRobDoneIssueData.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBClear HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepTagStep HumaDutWbRobEnqueue.

From Huma Require Import HumaDutNpcDeepTagBits HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutArbBus HumaDutCapture.
Module NpcDeepTagRelay.
Import RobExecute RobIssueData ArbBus RobIssue NpcDeepRelay NpcDeepTagStep.
Definition label st l:=word st (key l 236616).
Definition deps st l:=word st (key l 236617).
Definition masked (l:bool):=if l then ReadZero.L 53182 743 680 else ReadZero.L 53159 743 679.
Definition packet_mask l:=Tap (packet l) 257 (Some 26) 651 (if l then 546 else 545).
Lemma route d st after l k :
 observed d st -> DutEdge.updates d st after ->
 word st (address l)=val st (corrected l) -> flag st (issued l)=true -> 0<=k<32 ->
 label after l=serial (word st (channel l)) /\
 Z.testbit (deps after l) k=(contains (word st (channel l)) k && negb (StqFastTypeQBClear.cleared st k)).
Proof.
 intros H U X Y K.
 pose proof (proj1 (ready l)) as D.
 pose proof (slice d st (fresh l) 26 82 (Some (middle l)) H D ltac:(lia) ltac:(lia)
    ltac:(rewrite fresh_width;lia) ltac:(destruct l;reflexivity)) as Mid.
 change (StqWrite.cut (val st (fresh l)) 26 82 = StqWrite.cut (word st (channel l)) 38 82) in Mid.
 assert (A:register l 236616 58 5 /\ register l 236617 26 32 /\
    proper 32 (packet_mask l) /\ ReadZero.drives (masked l) 32 (NpcDeepTagBits.gate (packet_mask l)))
    by (destruct l;vm_compute;repeat constructor;discriminate).
 destruct A as (F&G&P&W). split.
 - pose proof (fields _ _ _ _ H U X Y _ _ _ F ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
   rewrite <- (sub _ 26 82 58 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Mid in Z0.
   exact (eq_trans Z0 (sub _ 38 82 70 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
 - pose proof (Capture.capture _ _ _ H U _ _ _ G) as Q.
   change (deps after l=StqWrite.cut (word st (address l)) 26 32) in Q.
   pose proof (slice d st (corrected l) 26 32
     (Some (Tap (ReadZero.id (masked l)) 32 None 743 (if l then 680 else 679)))
     H (good_packet l) ltac:(lia) ltac:(lia) ltac:(destruct l;vm_compute;discriminate)
     ltac:(destruct l;reflexivity)) as E.
   change (StqWrite.cut (val st (corrected l)) 26 32=word st (ReadZero.id (masked l))) in E.
   rewrite Q,X,E,(NpcDeepTagBits.masked _ _ H _ _ _ P W K).
   assert (T:pick st 32 (packet_mask l) = StqWrite.cut (word st (channel l)) 38 32).
   { change (StqWrite.cut (word st (packet l)) 26 32=StqWrite.cut (word st (channel l)) 38 32).
     rewrite (new_issue _ _ _ H Y),<- (sub _ 26 82 26 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)), Mid.
     exact (sub _ 38 82 38 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
   rewrite T. reflexivity.
Qed.
Theorem feedback init env s j l k :
 DutTrace.legal init env s (S j) -> candidate (fst(s(S j))) l=true -> 0<=k<32 ->
 let st:=fst(s j) in let after:=fst(s(S j)) in
 label after l=serial (word st (channel l)) /\
 Z.testbit (deps after l) k=(contains (word st (channel l)) k && negb (StqFastTypeQBClear.cleared st k)).
Proof.
 intros L C K st after.
 destruct (RobExecute.recent _ _ _ _ _ L C) as [R I].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
 pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
 exact (route _ _ _ _ _ H U X I K).
Qed.
End NpcDeepTagRelay.
