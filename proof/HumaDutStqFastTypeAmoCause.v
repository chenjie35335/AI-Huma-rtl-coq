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
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits HumaDutStqFastTypeAmoDecode.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoCond HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoExpose HumaDutStqFastTypeAmoCompact HumaDutStqFastTypeAmoIssue
 HumaDutStqFastTypeScReg HumaDutStqStaStage.
Module StqFastTypeAmoCause.
Import StqFastTypeAmoSlots.
Definition dispatched st i k :=
 exists p, (p<4)%nat /\ route st (StqFastTypeAmoWrite.ports i) p /\
   route st (StqFastTypeAmoCompact.ports p) k.
Lemma root_at i : (i<4)%nat -> id (root (StqFastTypeAmoCompact.ports i))=source i.
Proof. do 4 (destruct i;[reflexivity|]);lia. Qed.
Lemma capture i : (i<8)%nat -> MatchPipeEdge.r_ff 1 (line i) i 105.
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition opcode (s:nat->IFF) j i :=
 GprOriginMatch.insn (word (fst (s j)) (MatchDecodeBus.in_key i)) mod 128.
Lemma sent start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 word (fst (s (S j))) (line i)=1 -> opcode s j i=47.
Proof.
 intros L I Y. destruct (Z.eq_dec (opcode s j i) 47) as [E|E];[exact E|].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ (capture _ I)) as A.
 change (word (fst (s (S j))) (line i)=MatchExtract.cut (word (fst (s j)) (MatchDecodeBus.in_key i)) 105 1) in A.
 rewrite (StqFastTypeAmoDecode.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I E) in A. congruence.
Qed.
Lemma writing start env s j i :
 DutTrace.legal start env s (S j) -> (i<64)%nat ->
 let st:=fst (s (S j)) in hit st (StqFastTypeAmoWrite.ports i) 127 ->
 exists k, (k<8)%nat /\ dispatched st i k /\ opcode s j k=47.
Proof.
 intros L I st W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeAmoWrite.turn d st _ H I W) as [p [P [X B]]].
 pose proof (StqFastTypeAmoExpose.new d st H _ P B) as R.
 rewrite <- (root_at _ P) in R.
 destruct (StqFastTypeAmoCompact.turn d st _ H P R) as [k [K [Y V]]].
 exists k. split;[exact K|]. split;[exists p;tauto|].
 exact (sent _ _ _ _ _ L K (StqFastTypeAmoExpose.packet d st H _ K V)).
Qed.
Definition port p := Z.to_nat ((StqStaStage.first p-236413)/29).
Lemma index p : StqStaStage.member_port p ->
 (port p<3)%nat /\ id (root (StqFastTypeAmoIssue.ports (port p))) = Stq.id (StqStaStage.uop p).
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;repeat constructor. Qed.
Lemma used d st p : observed d st -> StqStaStage.member_port p ->
 StqFastTypeScReg.issued st p<>0 ->
 exists i,(i<64)%nat /\ route st (StqFastTypeAmoIssue.ports (port p)) i /\ word st (id (cell127 i))=1.
Proof.
 intros H P U. destruct (index _ P) as [R E].
 assert (D:hit st (StqFastTypeAmoIssue.ports (port p)) 127).
 { unfold hit. rewrite E,<- Reclaim.extract by lia.
   unfold StqFastTypeScReg.issued,StqWrite.cut in U. apply Z.eqb_eq.
   pose proof (bitSlice_bounds 127 (127+1) (word st (Stq.id (StqStaStage.uop p)))) as X.
   change (0<=bitSlice (word st (Stq.id (StqStaStage.uop p))) 127 (127+1)<2) in X. lia. }
 destruct (StqFastTypeAmoIssue.turn _ _ _ H R D) as [i [I [A B]]].
 exists i. exact (conj I (conj A (StqFastTypeAmoExpose.row_value d st H _ I B))).
Qed.
End StqFastTypeAmoCause.
