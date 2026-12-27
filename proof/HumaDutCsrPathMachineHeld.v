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
Module CsrPathMachineHeld.
Inductive key:=MTVec | MIE | MISA | MStatus.
Definition physical f :=match f with
 | MTVec=>235475 | MIE=>235486 | MISA=>235483 | MStatus=>235490 end.
Definition address f := match f with
 | MTVec=>773 | MIE=>772 | MISA=>769 | MStatus=>768 end.
Lemma falls d old : observed d old -> flag old 89879=false -> PhysicalGuard.read d old 57123 false.
Proof.
 intros H N. pose proof (proj1 (TrapNextReplay.trap_value _ _ H)) as F.
 destruct (CsrNormalDut.controls _ _ H (CsrPathTrapHeld.quiet _ _ H N)) as [M S].
 destruct (ModeDut.controls _ _ H) as [Y _].
 pose proof (ReadRoute.bit_value _ _ _ _ M) as U.
 pose proof (ReadRoute.bit_value _ _ _ _ Y) as V.
 rewrite (ReadRoute.bit_value _ _ _ _ S),U,andb_true_r in V.
 assert (Q:word old 89888=0).
 { rewrite (TrapPriority.encoded _ _ H),N. unfold TrapPriority.select.
   rewrite CsrPathProgress.masked_zero. reflexivity. }
 assert (C:TrapNextReplay.ret_m old=false /\ TrapNextReplay.ret_s old=false).
 { change ((bitSlice (word old 89888) 2 3=?1)=false /\ (bitSlice (word old 89888) 3 4=?1)=false).
   rewrite Q. split;reflexivity. }
 unfold TrapNextReplay.falls,TrapNextReplay.save_m,TrapNextReplay.save_s in F.
 rewrite U,<-V,(proj1 C),(proj2 C) in F. exact F.
Qed.
Lemma step init env s j f :
 DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 flag (fst(s j)) 89879=false ->
 word (fst(s(S j))) (physical f)=word (fst(s j)) (physical f).
Proof.
 intros L P N.
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [J U]].
 pose proof (DutEdge.previous _ _ _ _ L) as T.
 destruct (DutInput.at_edge _ _ _ _ T) as [d [H [I B]]].
 set (old:=fst(s j)) in *.
 assert (R:PhysicalGuard.read d old 2 true).
 { pose proof (Seip.input_bit d old (env j) 2 1 Retire.reset_row I B) as V.
   unfold MatchDecodeBus.powered in P. now rewrite P in V. }
 assert (No:flag old 57254=false).
 { rewrite (BankRead.grant_value _ _ H),(Grant.grant _ _ H).
   unfold Grant.access. rewrite N,andb_false_r. reflexivity. }
 assert (D:forall k w eq, row_at inputs 7 eq=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
 exists x, good d old w (node k) x).
 { intros k w i X. destruct (B _ _ _ X) as [x [A Z]]. exists x. exact (conj A (eq_trans (I _ _ _ X) Z)). }

 destruct f.
 - pose proof (CsrNormalInject.gate d old H 57266 232 57265 935 773
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (CsrPathHeld.drive _ _ _ _ H J U R D 235475 57266 57315 323805 323802 323803 323804 379671 834 309 22 166 449 11 169 1325
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
 - pose proof (f_equal (@fst Z Z) (TrapNextIrq.step _ _ _ _ L)) as V.
   fold old in V. unfold TrapNextIrq.advance,TrapNextIrq.enables,TrapNextIrq.mw,TrapNextIrq.sw,CsrReadonly.write in V.
   rewrite (ReadRoute.bit_value _ _ _ _ R),No in V. exact V.
 - pose proof (proj1 (proj2 (CsrNormalMisa.edge _ _ _ _ L))) as V. fold old in V.
   assert (W:CsrNormalMisa.run old=true).
   { unfold CsrNormalMisa.run,flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H R)). reflexivity. }
   unfold CsrNormalMisa.next,CsrNormalMisa.hit,CsrReadonly.write in V. rewrite W,No in V. exact V.
 - pose proof (CsrNormalInject.gate d old H 57281 239 57280 942 0x300
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
   pose proof (CsrNormalInject.gate d old H 57304 250 57303 953 0x100
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as C.
   pose proof (gate_or d old H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity) A C) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (CsrPathTrapHeld.drive _ _ _ _ H J U R D 235490 57123 57375 57383 323633 323629 323630 323632 379610 849 357 305 359 94 360 94 360 461 365 127 1264
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (falls _ _ H N) Gate).
Qed.
End CsrPathMachineHeld.
