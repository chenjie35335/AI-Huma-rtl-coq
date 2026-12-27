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
From Huma Require Import HumaDutCsrPathCompletion HumaDutCsrPathGroup HumaDutCsrPathGroupFlow
 HumaDutCsrPathGroupElim.
Module CsrPathGroupDone.
Import WbRobRetained WbRobGeneration CsrPathCompletion CsrPathRequest.
(* No CSR type or packet mask premise is needed. We only use the SYSTEM
   opcode to eliminate branch, load, store, atomic and move classes. *)
Theorem system init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.taken old=false ->
 ~RobHistory.expanded env s k n -> candidate (instruction s k old i)=true ->
 exists t m, origin env s k n t m /\ delivery s k n t.
Proof.
 intros L old n E IRQ D K. set (x:=instruction s k old i) in *. 
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & Cursor & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (J:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ Cursor I)).
 destruct (RobHistory.event _ _ _ _ _ L E i (Nat.le_refl _)) as [S0|Y];[|contradiction].
 destruct (WbRobGeneration.source _ _ _ _ _ P S0) as (t&m&O).
 exists t,m. split;[exact O|]. apply (once _ _ _ _ _ _ _ L E IRQ O).
 pose proof (proj1 (seed _ _ _ _ _ _ _ P O)) as A.
 apply (WbRobOrdinary.mask _ _ _ _ _ _ _ P A).
 pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_intror D)) as Z.
 change (x=GprOriginMatch.insn (GprOrigin.source s k i)) in Z.
 assert (NZ:GprOrigin.replay s k n<>0).
 { change (GprOrigin.source s k i<>0). intro Y. rewrite Y in Z. rewrite Z in K. discriminate. }
 pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Alloc.
 change (GprOrigin.source s k i=WbRobOrdinary.packet s t m) in Alloc.
 rewrite Alloc in Z. pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (proj1 (proj1 A)) as Bound.
 pose proof (prefix _ _ _ _ t P ltac:(lia)) as At.
 pose proof (proj1 (CsrNormalImmediate.instruction x (proj1 (code x) K))) as Opcode.
 rewrite Z in Opcode.
 destruct (CsrPathGroup.ordinary _ (CsrPathGroupFlow.sent _ _ _ _ _ At M Opcode)) as [G R].
 exact (conj G (CsrPathGroupElim.sent _ _ _ _ _ At M R)).
Qed.
(* Collision freedom is tested solely on the falling edge of pending[0].
   A different tag, a different edge and suppressed writes are unrestricted. *)
Definition owns st n :=
 ~WbRobLoadFire.claims st n /\
 forall w l r, In (w,(l,r)) WbRob.mapping -> WbRob.enabled st w=true ->
   WbRob.rob_idx st w=Z.of_nat n ->
    ReadZero.id (WbRob.completion w)=57471 /\ flag st 52753=false /\ flag st 56672=false.
Definition contract env s k n :=
 ~RobHistory.expanded env s k n /\
 forall t m, origin env s k n t m ->
 forall j,(S(S t)<=j<k)%nat -> WbRobTransition.clears s j n -> owns (fst(s j)) n.
Lemma fires init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate (instruction s k old i)=true -> contract env s k n ->
 CsrPathProgress.fired env s k.
Proof.
 intros L old n E N X [D A]. apply orb_false_iff in N as [IRQ _].
 destruct (system _ _ _ _ _ L E IRQ D X) as (t&m&O&j&J&Y&F&_).
 destruct (A t m O j J Y) as [Load Port]. destruct F as [(w&l&r&M&B&Tag)|Q];[|contradiction].
 destruct (Port w l r M B Tag) as [G [ALU MUL]]. unfold WbRob.enabled in B. rewrite G in B.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L) ltac:(lia))) as [d H].
 exists j. split;[lia|]. split;[exact (port _ _ H B ALU MUL)|].
 destruct O as [[_ [C _]] _]. split.
 - intros q Z0. pose proof (proj2 (proj1 (C q ltac:(lia)))) as R.
   change (sfind 2 (env q)=value 1 1) in R. unfold MatchDecodeBus.powered,flag,word. rewrite R. reflexivity.
 - intros q Z0. exact (proj1 (proj2 (C q ltac:(lia)))).
Qed.
End CsrPathGroupDone.
