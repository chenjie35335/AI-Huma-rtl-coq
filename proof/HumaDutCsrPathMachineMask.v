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
From Huma Require Import HumaDutGprOpFlow HumaDutGprOpRaw HumaDutGprOpPins HumaDutGprLastImmRaw HumaDutGprLastImmPins
 HumaDutGprLastNormal HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeGate HumaDutExAlu.

From Huma Require Import HumaDutLoadHistory HumaDutStqFastTypeFlow HumaDutPc HumaDutCsrPathId HumaDutCsrPathFlow HumaDutCsrPathRaw HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutNpcDeepFormats HumaDutNpcDeepDecode HumaDutNpcDeepPins.

From Huma Require Import HumaDutGprIqHistory HumaDutCsrPathDecoded HumaDutRobDoneDispatch HumaDutGprOpIqTree
 HumaDutGprOpIqPacket HumaDutGprOpIqRoute HumaDutCsrPathIqFf HumaDutCsrPathIq.
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathLink HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutCsrPathRename HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllocation HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrPathClassHistory HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType
 HumaDutCsrPathRowCsr HumaDutCsrPathClassHistory.
From Huma Require Import HumaDutCsrPathSerialOwner HumaDutCsrNormalBuffer HumaDutCsrNormalHistory.
From Huma Require Import HumaDutTrapPriority HumaDutBankRead HumaDutCsrPathSerialLive.
From Huma Require Import HumaDutWbRobExpected HumaDutWbRobCapture HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrNormalInject HumaDutCsrPathTrapHeld.
From Huma Require Import HumaDutSeip HumaDutGrant HumaDutBankPins HumaDutBankRef HumaDutCsrReadonly HumaDutCsrWrite.
From Huma Require Import HumaDutModeDut HumaDutCsrPathHeld HumaDutCsrNormalDut HumaDutCsrNormalMisa HumaDutTrapNextIrq HumaDutTrapNextReplay HumaDutCsrPathMachineTail.
From Huma Require Import HumaDutCsrPathMachineHeld HumaDutTrapNextVector HumaDutCsrNormalMisaValue HumaCsrChecker.
From Huma Require Import HumaDutStatusShadow.
Module CsrPathMachineMask.
Import CsrPathMachineHeld.
Lemma put q b x :
 Z.land q 0xaaa=q -> Z.land b 0xaaa=b ->
 Z.land (TrapNextIrq.put q b x) 0xaaa=TrapNextIrq.put q b x.
Proof.
 intros Q B. unfold TrapNextIrq.put,band. rewrite !Zmod_mod,<- !Z.land_ones by lia.
 apply Z.bits_inj. intro n.
 pose proof (f_equal (fun z=>Z.testbit z n) Q) as T.
 pose proof (f_equal (fun z=>Z.testbit z n) B) as U.
 cbn beta in T,U. rewrite Z.land_spec in T,U.
 rewrite !Z.land_spec,!Z.lor_spec,!Z.land_spec.
 destruct (Z.testbit 0xaaa n);[now rewrite andb_true_r|].
 rewrite andb_false_r in T,U. rewrite <- T,<- U. now rewrite !andb_false_r.
Qed.
Lemma mie s k :
 Z.land (fst (TrapNextIrq.replay s k)) 0xaaa=fst (TrapNextIrq.replay s k).
Proof.
 induction k as [|k IH];[reflexivity|].
 cbn [TrapNextIrq.replay]. unfold TrapNextIrq.advance. destruct (flag _ _);[|reflexivity].
 cbn [fst]. unfold TrapNextIrq.enables. destruct (_ || _);[|exact IH].
 apply put;[exact IH|]. unfold TrapNextIrq.mask. destruct (TrapNextIrq.mw _);[reflexivity|].
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Definition compatible (s:nat->IFF) k f :=
 match f with
 | MIE=>True
 | MTVec=>forall j, TrapNextVector.latest s k true=Some j ->
       Z.testbit (word (fst(s j)) 323818) 1=false
 | MISA=>forall j, CsrNormalMisaValue.latest s k j ->
       Z.land (word (fst(s j)) 323818) 0x3c000000=0
 | MStatus=>StatusShadow.compatible s k
 end.
Lemma blank q m b : 0<=q<2^32 -> Z.lor m b=Z.ones 32 -> Z.land q b=0 -> Z.land q m=q.
Proof.
 intros Q E M. pose proof (f_equal (Z.land q) E) as L.
 now rewrite Z.land_lor_distr_r,M,Z.lor_0_r,Z.land_ones,(Z.mod_small _ _ Q) in L by lia.
Qed.
Lemma clean init env s k f :
 DutTrace.legal init env s k -> k<>O -> compatible s k f ->
 let q:=word (fst(s k)) (physical f) in Z.land q (CsrPathMachineTail.bits (address f))=q.
Proof.
 intros L NZ C q. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (B:0<=q<2^32).
 { unfold q. destruct f.
   - exact (proj1 (PhysicalPc.get _ _ H 235475 32 848 834 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 235486 32 848 845 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 235483 32 848 842 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get _ _ H 235490 32 848 849 ltac:(vm_compute;auto))). }
 destruct f.
 - apply (blank _ 4294967293 2 B eq_refl).
   destruct k as [|k];[contradiction|]. unfold q.
   change (Z.land (TrapNextVector.current (fst(s (S k))) true) 2=0).
   rewrite (TrapNextVector.reconstruct_vector _ _ _ _ _ L). unfold TrapNextVector.last_value.
   destruct (TrapNextVector.latest _ _ _) as [j|] eqn:E;[|reflexivity].
   unfold compatible in C. specialize (C j E).
   apply Z.bits_inj. intro n. rewrite Z.land_spec,Z.testbit_0_l.
   change (Z.testbit (word (fst (s j)) 323818) n && Z.testbit (2^1) n=false).
   rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 1 n);subst;[rewrite C|];now rewrite ?andb_false_r.
 - destruct k as [|k];[contradiction|].
   pose proof (mie s (S k)) as I. rewrite <- (TrapNextIrq.reconstruction _ _ _ _ L) in I. exact I.
 - apply (blank _ 3288334335 0x3c000000 B eq_refl).
   unfold q. cbn [physical]. rewrite (CsrNormalMisa.replay _ _ _ _ L NZ).
   destruct (CsrNormalMisaValue.origin s k) as [Z|(j&J&Z)];rewrite Z;[reflexivity|exact (C _ J)].
 - destruct k as [|k];[contradiction|].
   exact (blank _ 8264170 0xff81e615 B eq_refl (proj2 (StatusShadow.exact_mask _ _ _ _ L) C)).
Qed.
End CsrPathMachineMask.
