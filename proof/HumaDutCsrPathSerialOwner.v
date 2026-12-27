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
From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrNormalSlotFields HumaDutCsrNormalIssue.

From Huma Require Import HumaDutMatchRead HumaDutGprLastOp HumaDutSqNextReplay HumaDutStqFastTypeLink
 HumaDutGprIqGrant HumaDutCsrPathRequest HumaDutCsrPathWindow HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathClassFlow.
From Huma Require Import HumaDutCsrPathElim HumaDutWbRobGroup HumaDutGprIqDispatch HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutCsrNormalSlotGate.
From Huma Require Import HumaDutCsrPathMux HumaDutGprOpSelect HumaDutGprOpSource HumaDutExAluGpr HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutNpcDeepLifeWindow HumaDutNpcDeepLifeWait
 HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneStep HumaDutRobDoneOccupancy HumaDutRobDoneSpan
 HumaDutRobDoneCapacity HumaDutRobDoneRetention HumaDutSqNextFields HumaDutSqNextEntries HumaDutCsrPathHead HumaDutWbRobOrigin.
From Huma Require Import HumaDutCsrPathResident HumaDutCsrPathSerialFirst HumaDutCsrPathSerialType.
Module CsrPathSerialOwner.
Import WbRobRetained CsrPathRowHistory CsrPathResident.
Lemma inserted init env s t m :
 DutTrace.legal init env s (S(S t)) ->
 let st:=fst(s(S t)) in
 running env s (S t) -> RobEnqueue.active st m ->
 word st (id (GprOpSelect.ty (GprOpSelect.port m)))=7 ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=7 ->
 exists n,(n<128)%nat /\ head s (S(S t)) n /\ WbRobOwner.allocated s t n /\
  WbRobEnqueue.targets st n m.
Proof.
 intros L st [P [F R]] A X K.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H]. fold st in H.
 destruct (CsrPathSerialFirst.first _ _ H _ A X) as [B G].
 pose proof (proj2 (RobEnqueue.position d st H m A)) as Y.
 unfold RobEnqueue.target,RobProgress.address in Y. rewrite B,G in Y. change (RobDispatch.index st m=(RobCursor.head st+0) mod 128) in Y. rewrite Z.add_0_r in Y.
 pose proof (proj1 (RobCursor.on_trace _ _ _ _ U)) as V. fold st in V.
 rewrite (Z.mod_small _ _ V) in Y.
 set (n:=Z.to_nat (RobCursor.head st)).
 assert (N:(n<128)%nat) by (unfold n;lia).
 assert (T:WbRobEnqueue.targets st n m) by (split;[exact A|unfold n;rewrite Z2Nat.id by lia;exact Y]).
 destruct (WbRobEnqueue.selected _ _ _ _ H N T) as [Z D].
 exists n. split;[exact N|]. split;[|exact (conj Z T)].
 destruct (NpcDeepLifeWindow.next _ _ _ _ L (conj P F)) as (_&Bounds&M&_).
 split.
 - rewrite M. unfold RobHeadStep.moved. fold st. unfold RobCapacity.bounded,RobOccupancy.used in Bounds. fold st in Bounds.
   replace (Z.of_nat (RobSpan.count st)) with 0 by lia.
   rewrite Z.add_0_r,(Z.mod_small _ _ V). unfold n. now rewrite Z2Nat.id by lia.
 - split.
   + destruct (NpcDeepLifeWindow.inserted _ _ _ _ _ L (conj P F) N Z) as (x&I&_). lia.
   + cbn [GprOrigin.replay]. rewrite R. fold st. rewrite Z. unfold GprOrigin.packet_at. fold st. rewrite D. exact K.
Qed.
Lemma stable init env s t j n :
 DutTrace.legal init env s j -> (S(S t)<=j)%nat -> (n<128)%nat ->
 head s (S(S t)) n ->
 (forall q,(S(S t)<=q<j)%nat -> running env s q) ->
 MatchDecodeBus.powered (env j)=true ->
 head s j n /\ unallocated s (S(S t)) j n.
Proof.
 induction j as [|j IH];intros L J N A R B;[lia|].
 destruct (Nat.eq_dec j (S t)) as [->|D];[split;[exact A|intros p I;lia]|].
 pose proof (R j ltac:(lia)) as Y.
 destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) N A ltac:(intros;apply R;lia) (proj1 Y)) as [C U].
 split;[exact (advance _ _ _ _ _ L ltac:(lia) N Y B C)|].
 intros p I. destruct (Nat.eq_dec p j) as [->|E];[exact (active _ _ _ _ _ L ltac:(lia) N C)|apply U;lia].
Qed.
Theorem identify init env s j k :
 DutTrace.legal init env s k -> (0<j<k)%nat ->
 CsrNormalSlotMux.load (fst(s j))=true ->
 (forall q,(j<=q<k)%nat -> running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 RobFlags.kind (fst(s k)) O=7 /\
 exists t m, WbRobNonzero.allocated_lane s k (RobPhysical.index (fst(s k)) O) t m /\
   CsrPathRowIssue.route s t m j O.
Proof.
 intros L J Load R P.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 pose proof (eq_trans (eq_sym (CsrNormalIssue.accepted _ _ H)) Load) as E.
 destruct (CsrPathRowIssue.issued _ _ _ _ O Lj (proj1 J) ltac:(lia)
    (proj1 (proj1 (andb_true_iff _ _) E))) as (t&m&D&G&A&_&Run).
 destruct D as (i&Y&W). pose proof (proj1 (proj1 Y)) as T.
 destruct (CsrPathSerialType.sent _ _ _ t m j Lj ltac:(lia) (proj1 A)
    (fun q V=>proj2 (proj2 (Run q V))) G Load) as [X K].
 destruct (inserted _ _ _ _ _ (prefix _ _ _ _ _ Lj T) (Run (S t) ltac:(lia)) A X K)
   as (n&N&C&B&U).
 assert (S0:forall q,(S(S t)<=q<k)%nat -> running env s q).
 { intros q Q. destruct (Nat.lt_ge_cases q j);[apply Run|apply R];lia. }
 destruct (stable _ _ _ t _ n L ltac:(lia) N C S0 P) as [Hd Z0]. pose proof (proj1 Hd) as Z.
 assert (V:RobPhysical.index (fst(s k)) O=n).
 { unfold RobPhysical.index,RobPort.address. rewrite Z,Z.add_0_r,Z.mod_small,Nat2Z.id by lia. reflexivity. }
 split;[exact (CsrPathResident.selected _ _ _ _ _ L Hd)|]. rewrite V. exists t,m. split;[|exists i;exact (conj Y W)].
 split;[|exact U]. split;[lia|exact (conj B Z0)].
Qed.
End CsrPathSerialOwner.
