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
From Huma Require Import HumaDutCsrPathInject HumaDutCsrPathWrite HumaDutCsrPathStep HumaDutCsrPathMachineMask HumaDutStatusBits HumaDutIrqBits HumaDutIrqCapture.
From Huma Require Import HumaDutCsrPathAliasPending.
Module CsrPathAliasWindow.
Import CsrPathAliasPending CsrPathWrite CsrPathInject.
Definition pending_bit (s:nat->IFF) j i:=Z.testbit (word (fst(s j)) 235487) i.
Definition run (env:nat->State) (s:nat->IFF) j k :=
 forall q, (j<=q<k)%nat -> MatchDecodeBus.powered (env q)=true /\ flag (fst(s q)) 89879=false.
Definition ext pins i:=
 if i=?11 then flag pins 4 else if i=?9 then flag pins 6 else if i=?7 then flag pins 8 else false.
Definition data pins i:=
 if i=?11 then flag pins 3 else if i=?9 then flag pins 5 else flag pins 7.
Definition restored (env:nat->State) s j k i:=
 forall q,(j<=q<k)%nat -> ext (env q) i=true ->
 (forall t,(q<t<k)%nat -> ext (env t) i=false) -> data (env q) i=pending_bit s j i.
Lemma step init env s q i :
 DutTrace.legal init env s (S q) -> MatchDecodeBus.powered (env q)=true ->
 flag (fst(s q)) 89879=false -> 0<=i<32 ->
 pending_bit s (S q) i=if ext (env q) i then data (env q) i else pending_bit s q i.
Proof.
 intros L P N I. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 assert (No:flag (fst(s q)) 57254=false).
 { rewrite (BankRead.grant_value _ _ H),(Grant.grant _ _ H).
   unfold Grant.access. rewrite N,andb_false_r. reflexivity. }
 unfold pending_bit. rewrite (CsrPathStep.step _ _ _ _ L). unfold CsrPathStep.advance.
 unfold MatchDecodeBus.powered in P. rewrite P. unfold drive,on_edge,pending,machine,supervisor,CsrReadonly.write.
 rewrite No. cbn [andb orb]. unfold ext,data.
 destruct (flag (env q) 4 || flag (env q) 6 || flag (env q) 8) eqn:A.
 - rewrite injected by exact I. unfold override.
   destruct (Z.eqb_spec i 11);[subst;reflexivity|].
   destruct (Z.eqb_spec i 9);[subst;reflexivity|].
   destruct (Z.eqb_spec i 7);[subst;reflexivity|reflexivity].
 - rewrite !orb_false_iff in A. destruct A as [[A B] C]. rewrite A,B,C.
   destruct (i=?11),(i=?9),(i=?7);reflexivity.
Qed.
Theorem stable init env s j k i :
 DutTrace.legal init env s k -> (j<=k)%nat -> 0<=i<32 -> run env s j k ->
 restored env s j k i -> pending_bit s k i=pending_bit s j i.
Proof.
 induction k as [|k IH];intros L J I D R.
 - replace j with O by lia;reflexivity.
 - destruct (Nat.eq_dec j (S k)) as [->|Z];[reflexivity|].
   destruct (D k ltac:(lia)) as [P N]. rewrite (step _ _ _ _ _ L P N I).
   destruct (ext (env k) i) eqn:T.
   + apply (R k ltac:(lia) T). intros t B. lia.
   + apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia|exact I|intros q B;apply D;lia|].
     intros q B A C. apply (R q ltac:(lia) A). intros t E.
     destruct (Nat.eq_dec t k) as [->|U];[exact T|apply C;lia].
Qed.
Definition machine_ok env s j k :=
 restored env s j k 11 /\ restored env s j k 9 /\ restored env s j k 7.
Lemma mip init env s j k :
 DutTrace.legal init env s k -> (0<j<=k)%nat -> run env s j k ->
 machine_ok env s j k -> word (fst(s k)) 235487=word (fst(s j)) 235487.
Proof.
 intros L J D (A&B&C).
 assert (M:forall n,(n<32)%nat -> restored env s j k (Z.of_nat n)).
 { intros n R. destruct (Z.eq_dec (Z.of_nat n) 11) as [->|X];[exact A|].
   destruct (Z.eq_dec (Z.of_nat n) 9) as [->|Y];[exact B|].
   destruct (Z.eq_dec (Z.of_nat n) 7) as [->|Z];[exact C|].
   intros q P E. unfold ext in E. rewrite (proj2 (Z.eqb_neq _ _) X),(proj2 (Z.eqb_neq _ _) Y),(proj2 (Z.eqb_neq _ _) Z) in E. discriminate. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ j L ltac:(lia))) as [p V].
 apply (StatusBits.bounded _ _ (proj1 (PhysicalPc.get _ _ H 235487 32 848 846 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ V 235487 32 848 846 ltac:(vm_compute;auto)))).
 intros n R. exact (stable _ _ _ _ _ (Z.of_nat n) L (proj2 J) ltac:(lia) D (M n R)).
Qed.
Definition sip_ok env s j k :=
 Z.testbit (word (fst(s k)) 235491) 9=true -> restored env s j k 9.
Lemma sip init env s j k :
 DutTrace.legal init env s k -> (j<=k)%nat -> run env s j k ->
 sip_ok env s j k -> let deleg:=word (fst(s k)) 235491 in
 Z.land (Z.land (word (fst(s k)) 235487) 0x222) deleg =
 Z.land (Z.land (word (fst(s j)) 235487) 0x222) deleg.
Proof.
 intros L J D R deleg. apply Z.bits_inj. intro n. rewrite !Z.land_spec.
 destruct (Z.testbit deleg n) eqn:E;[rewrite !andb_true_r|now rewrite !andb_false_r].
 destruct (Z.testbit 0x222 n) eqn:M;[rewrite !andb_true_r|now rewrite !andb_false_r].
 assert (B:0<=n<10).
 { destruct (Z_lt_ge_dec n 0) as [P|P].
   - rewrite Z.testbit_neg_r in M by lia;discriminate.
   - destruct (Z_lt_ge_dec n 10);[lia|]. rewrite Z.bits_above_log2 in M by (simpl;lia). discriminate. }
 apply (stable _ _ _ _ _ n L J ltac:(lia) D).
 destruct (Z.eq_dec n 9) as [->|Y];[exact (R E)|].
 intros q U H. unfold ext in H.
 rewrite (proj2 (Z.eqb_neq n 11) ltac:(lia)),(proj2 (Z.eqb_neq _ _) Y) in H.
 destruct (Z.eqb_spec n 7) as [->|];discriminate.
Qed.
End CsrPathAliasWindow.
