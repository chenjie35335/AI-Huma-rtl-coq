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
Module CsrPathHeld.
Inductive key := MScratch | STVec | SScratch | SATP | MEDeleg | MIDeleg | Trap (f:CsrPathTrapHeld.key).
Definition physical f := match f with
 | MScratch=>235489 | STVec=>235477 | SScratch=>235479 | SATP=>235481
 | MEDeleg=>235492 | MIDeleg=>235491
 | Trap c=>CsrPathTrapHeld.physical c end.
Definition bank f := match f with
 | MScratch=>BankPins.csr34 | STVec=>BankPins.csr46
 | SScratch=>BankPins.csr52 | SATP=>BankPins.csr53
 | MEDeleg=>BankPins.csr42 | MIDeleg=>BankPins.csr43
 | Trap c=>CsrPathTrapHeld.bank c end.
Section Cell.
Variables d old p next:State.
Hypothesis H:observed d old.
Hypothesis J:observed p old.
Hypothesis U:DutEdge.updates p old next.
Hypothesis R:PhysicalGuard.read d old 2 true.
Hypothesis D:forall k w eq, row_at inputs 7 eq=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
 exists x, good d old w (node k) x.
Lemma drive q g en v out mid last n nq pg ng nv nout nmid nlast ni :
  located 848 nq q 32 -> located 325 nv v 32 ->
  row_at cells pg ng = Some (eqn en (VExprBinOp VBinBOr (RV.lit 1 0) (node g))) ->
  row_at cells 329 nout = Some (assignment out 32 (VExprCond (node en) (node v) (node q))) ->
  row_at cells 334 nmid = Some (assignment mid 32 (VExprCond (node 2) (node out) (node n))) ->
  row_at cells 339 nlast = Some (assignment last 32 (VExprCond (node 2) (node mid) (RV.lit 32 0))) ->
  row_at inputs 7 ni=Some (RV.Eqn n 32 false None (RV.resize 32 (RV.lit 1 0))) ->
  row_at cells 848 nq = Some (EdgeRetire.register q 32 last) ->
  PhysicalGuard.read d old g false -> word next q=word old q.
Proof.
  intros Q V E O M L I F W. destruct (D _ _ _ I) as [x X].
  assert (Y:PhysicalGuard.read d old en false).
  { apply (compute _ _ H _ _ _ _ _ _ E).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in W.
    rewrite W. reflexivity. }
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ O ltac:(lia) Y
    (PhysicalPc.get d old H _ _ _ _ V) (PhysicalPc.get d old H _ _ _ _ Q)) as A.
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) R A X) as Mid.
  assert (Z0:good d old 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) R Mid Z0) as G.
  assert (Loc:located 339 nlast last 32) by (unfold located;rewrite L;split;reflexivity).
  exact (CsrNormalBuffer.sample _ _ H _ _ _ _ _ _ _ _ _ _ J U F Loc ltac:(lia) G).
Qed.
End Cell.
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
 destruct f;[| | | | | |exact (CsrPathTrapHeld.step _ _ _ _ _ L P N)].
 - pose proof (CsrNormalInject.gate d old H 57279 238 57278 941 832
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235489 57279 57372 323649 323646 323647 323648 379611 848 309 33 167 450 12 170 1265
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
 - pose proof (CsrNormalInject.gate d old H 57289 243 57288 946 261
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235477 57289 57411 323571 323568 323569 323570 379584 836 309 45 170 453 15 173 1238
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
 - pose proof (CsrNormalInject.gate d old H 57294 245 57293 948 320
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235479 57294 57425 323472 323468 323469 323471 379558 838 309 50 171 454 16 174 1212
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
 - pose proof (CsrNormalInject.gate d old H 57298 247 57297 950 384
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   assert (Satp:PhysicalGuard.read d old 57435 false).
   { apply (compute _ _ H 57435 1 309 53
      (VExprBinOp VBinBAnd (node 57298) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
     unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Gate.
     rewrite Gate. reflexivity. }
   exact (drive _ _ _ _ H J U R D 235481 57435 57442 323426 323423 323424 323425 379535 840 316 11 172 455 17 175 1189
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) 
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Satp).
 - pose proof (CsrNormalInject.gate d old H 57285 241 57284 944 770
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235492 57285 57397 323615 323611 323613 323614 379607 851 309 40 169 452 14 172 1261
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
 - pose proof (CsrNormalInject.gate d old H 57283 240 57282 943 771
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Gate.
   unfold CsrReadonly.write in Gate. rewrite No in Gate.
   exact (drive _ _ _ _ H J U R D 235491 57283 57390 323623 323620 323621 323622 379608 850 309 37 168 451 13 171 1262
      ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Gate).
Qed.
End CsrPathHeld.
