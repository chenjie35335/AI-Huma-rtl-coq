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
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutStq HumaDutStqUpdate HumaDutStqWrite HumaDutRobDoneTally
 HumaDutNpcDeepPickCount HumaDutNpcDeepPickCompare HumaDutNpcDeepPickSelect HumaDutNpcDeepIqRoute HumaDutRobDoneOffers.
From Huma Require Import HumaDutNpcDeepPickRequest HumaDutNpcDeepIqBranch HumaDutNpcDeepFlow HumaDutNpcDeepInverse.
Module NpcDeepPickCircuit.
Import ReadZero NpcDeepIqBranch MatchExtract.
Record pins := Pins {br:link; direct:link; indirect:link; pc_rel:link; fired:link}.
Definition ps:=[2;3;17;18;19;20;21;67]%nat.
Definition rows:=[Pins (L 219870 2 402) (L 219872 2 403) (L 219874 2 404) (L 219873 17 335) (L 219875 67 438);
Pins (L 219911 2 617) (L 219912 2 618) (L 219914 2 619) (L 219913 18 25) (L 219915 67 458);
Pins (L 219952 2 838) (L 219953 2 839) (L 219955 2 840) (L 219954 18 133) (L 219956 67 478);
Pins (L 219993 2 1065) (L 219994 2 1066) (L 219996 2 1067) (L 219995 19 34) (L 219997 67 498);
Pins (L 220034 2 1298) (L 220035 2 1299) (L 220037 2 1300) (L 220036 19 142) (L 220038 67 518);
Pins (L 220074 3 137) (L 220076 3 138) (L 220078 3 139) (L 220077 20 49) (L 220079 67 538);
Pins (L 220115 3 382) (L 220116 3 383) (L 220119 3 384) (L 220117 20 157) (L 220120 67 558);
Pins (L 220156 3 630) (L 220157 3 631) (L 220159 3 632) (L 220158 21 62) (L 220160 67 576)].

Definition z:=L 0 0 0.
Definition pin i:=nth i rows (Pins z z z z z).
Definition check f i:=
 let p:=pin i in let a:=op (kind (lane i)) in
 drives_b f (br p) 1 (VExprBinOp VBinEq a (RV.lit 5 4)) &&
 drives_b f (direct p) 1 (VExprBinOp VBinEq a (RV.lit 5 1)) &&
 drives_b f (indirect p) 1 (VExprBinOp VBinEq a (RV.lit 5 2)) &&
 drives_b f (pc_rel p) 1 (VExprBinOp VBinLOr (op (br p)) (op (direct p))) &&
 drives_b f (fired p) 1 (VExprBinOp VBinLOr (op (pc_rel p)) (op (indirect p))).
Lemma cert : forallb (check (WbRobMask.cache ps)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fired_key i : (i<8)%nat -> id (fired (pin i))=Stq.id (NpcDeepPickRequest.fire i).
Proof. intro I. do 8 (destruct i;[reflexivity|]);lia. Qed.
Theorem requested d st i : observed d st -> (i<8)%nat ->
 StqWrite.flag_of st (NpcDeepPickRequest.fire i)=NpcDeepInverse.branch (NpcDeepFlow.rb NpcDeepFlow.Kind st i).
Proof.
 intros H I. unfold StqWrite.flag_of. rewrite <- (fired_key i I).
 pose proof (proj1 (forallb_forall _ _) cert i (proj2 (in_seq 8 0 i) ltac:(lia))) as C.
 unfold check in C. rewrite !andb_true_iff in C. destruct C as ((((A&B)&D)&E)&F).
 assert (V:verify (WbRobMask.cache NpcDeepIqBranch.ps) (lane i)=true)
  by (apply (proj1 (forallb_forall _ _) certified);apply nth_In;exact I).
 unfold verify in V. rewrite !andb_true_iff in V. destruct V as (((U&_)&_)&_).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (GprPositiveMask.width _ _ _ U)) as W.
 assert (T:NpcDeepFlow.rb NpcDeepFlow.Kind st i=word st (id (kind (lane i)))).
 { unfold NpcDeepFlow.rb. rewrite <- (proj1 (coords _ I)).
   change (bitSlice (word st (id (kind (lane i)))) 0 5=word st (id (kind (lane i)))).
   rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. exact (Z.mod_small _ _ (proj1 W)). }
 rewrite T.
 pose proof (equal _ _ H _ 5 _ _ _ 4 (GprPositiveMask.extract _ _ _ _ A) W ltac:(split;[lia|reflexivity])) as X.
 pose proof (equal _ _ H _ 5 _ _ _ 1 (GprPositiveMask.extract _ _ _ _ B) W ltac:(split;[lia|reflexivity])) as Y.
 pose proof (equal _ _ H _ 5 _ _ _ 2 (GprPositiveMask.extract _ _ _ _ D) W ltac:(split;[lia|reflexivity])) as Z0.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ E) X Y) as G.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ F) G Z0)).
Qed.
End NpcDeepPickCircuit.
