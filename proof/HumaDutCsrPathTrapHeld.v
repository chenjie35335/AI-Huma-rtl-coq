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
From Huma Require Import HumaDutCsrNormalInject HumaDutCsrNormalDut HumaDutCsrNormalPins.
From Huma Require Import HumaDutSeip HumaDutGrant HumaDutBankPins HumaDutBankRef HumaDutCsrReadonly HumaDutCsrWrite.
Module CsrPathTrapHeld.
Lemma quiet d old : observed d old -> flag old 89879=false -> LdEnable.trap old=false.
Proof.
 intros H F. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as E. rewrite F in E.
 pose proof (CsrIrq.land _ _ H 89897 288 72 89879 89896 _ _ ltac:(vm_compute;reflexivity)
   E (tap_bit _ _ H 89896 266 46 ltac:(vm_compute;auto))) as X.
 pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual _ _ H))) as T.
 unfold LdEnable.trap. rewrite <-T. exact (ReadRoute.bit_value _ _ _ _ X).
Qed.
Section Cell.
Variables d old p next:State.
Hypothesis H:observed d old.
Hypothesis J:observed p old.
Hypothesis U:DutEdge.updates p old next.
Hypothesis R:PhysicalGuard.read d old 2 true.
Hypothesis D:forall k w eq, row_at inputs 7 eq=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
 exists x, good d old w (node k) x.
Lemma drive q trap g en v out mid last n nq pg ng pv nv po nout pm nmid pl nlast ni :
  located 848 nq q 32 -> located pv nv v 32 ->
  row_at cells pg ng = Some (eqn en (VExprBinOp VBinBOr (node trap) (node g))) ->
  row_at cells po nout = Some (assignment out 32 (VExprCond (node en) (node v) (node q))) ->
  row_at cells pm nmid = Some (assignment mid 32 (VExprCond (node 2) (node out) (node n))) ->
  row_at cells pl nlast = Some (assignment last 32 (VExprCond (node 2) (node mid) (RV.lit 32 0))) ->
  row_at inputs 7 ni=Some (RV.Eqn n 32 false None (RV.resize 32 (RV.lit 1 0))) ->
  row_at cells 848 nq = Some (EdgeRetire.register q 32 last) ->
  PhysicalGuard.read d old trap false -> PhysicalGuard.read d old g false -> word next q=word old q.
Proof.
  intros Q V E O M L I F A0 W. destruct (D _ _ _ I) as [x X].
  pose proof (gate_or _ _ H _ _ _ _ _ _ _ E A0 W) as Y.
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ O ltac:(lia) Y
    (PhysicalPc.get d old H _ _ _ _ V) (PhysicalPc.get d old H _ _ _ _ Q)) as A.
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) R A X) as Mid.
  assert (Z0:good d old 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) R Mid Z0) as G.
  assert (Loc:located pl nlast last 32) by (unfold located;rewrite L;split;reflexivity).
  exact (CsrNormalBuffer.sample _ _ H _ _ _ _ _ _ _ _ _ _ J U F Loc ltac:(lia) G).
Qed.
End Cell.

Inductive key := MEPC | MCause | MTVal | SCause | SEPC | STVal.
Definition physical f:=match f with
 | MEPC=>235484 | MCause=>235485 | MTVal=>235488 | SCause=>235478 | SEPC=>235476 | STVal=>235480 end.
Definition bank f:=match f with
 | MEPC=>CsrNormalPins.csr39
 | MCause=>CsrNormalPins.csr40
 | MTVal=>CsrNormalPins.csr41
 | SCause=>CsrNormalPins.csr45
 | SEPC=>CsrNormalPins.csr47
 | STVal=>CsrNormalPins.csr48 end.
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

 destruct (CsrNormalDut.controls _ _ H (quiet _ _ H N)) as [M S0].
 destruct f.
 - pose proof (CsrNormalInject.gate d old H 57268 233 57267 936 833
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235484 57020 57268 57323 323792 323789 323790 323791 379670 843 346 64 348 243 352 201 355 278 356 166 1324
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) M Gate).
 - pose proof (CsrNormalInject.gate d old H 57271 234 57269 937 834
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235485 57020 57271 57330 323784 323781 323782 323783 379668 844 346 65 359 98 360 98 360 465 365 130 1322
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) M Gate).
 - pose proof (CsrNormalInject.gate d old H 57277 237 57276 940 835
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235488 57020 57277 57365 323655 323651 323652 323653 379612 847 346 66 348 242 352 200 355 277 356 165 1266
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) M Gate).
 - pose proof (CsrNormalInject.gate d old H 57292 244 57290 947 322
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235478 57099 57292 57418 323564 323561 323562 323563 379582 837 352 194 358 138 359 96 360 96 360 463 1236
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) S0 Gate).
 - pose proof (CsrNormalInject.gate d old H 57287 242 57286 945 321
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235476 57099 57287 57404 323576 323573 323574 323575 379585 835 352 193 355 272 356 160 357 304 358 134 1239
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) S0 Gate).
 - pose proof (CsrNormalInject.gate d old H 57296 246 57295 949 323
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235480 57099 57296 57433 323463 323460 323461 323462 379557 839 352 195 355 271 356 159 357 303 358 133 1211
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) S0 Gate).
Qed.
End CsrPathTrapHeld.
