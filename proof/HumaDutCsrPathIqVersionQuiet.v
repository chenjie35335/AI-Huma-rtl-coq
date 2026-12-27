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
From Huma Require Import HumaDutCsrPathSerialLive HumaDutSpecCommit HumaDutStateNextCondition.
Module CsrPathIqVersionQuiet.
Import CsrNormalSlotHistory WbRobRetained CsrPathRowHistory CsrNormalSlotMux CsrPathSerialLive.
Import CsrPathSerialOwner.
Lemma dispatch init env s k j :
 DutTrace.legal init env s k -> (0<j<k)%nat ->
 CsrNormalSlotMux.load (fst(s j))=true ->
 (forall q,(j<=q<k)%nat -> running env s q) ->
 MatchDecodeBus.powered (env k)=true ->
 exists t m, WbRobNonzero.allocated_lane s k (RobPhysical.index (fst(s k)) O) t m /\
 (S t<j)%nat /\ Done.count (fst(s(S t)))=0 /\
 (forall q,(S t<=q<k)%nat -> running env s q) /\
 (forall q,(S t<q<k)%nat -> RobSpan.count (fst(s q))=O) /\
 (forall r, SpecCommit.quiet env s r (S t) (Nat.pred k)).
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
 exists t,m. split;[rewrite V;split;[|exact U];split;[lia|exact (conj B Z0)]|].
 split;[lia|]. split.
 - destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [e H0].
   exact (proj1 (CsrPathSerialFirst.first _ _ H0 _ A X)).
 - split;[intros q Q;destruct (Nat.lt_ge_cases q j);[apply Run|apply R];lia|].
   assert (Stall:forall q,(S t<q<k)%nat -> RobSpan.count (fst(s q))=O).
   { intros q Q. pose proof (S0 q ltac:(lia)) as R0.
     pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as L0.
     pose proof (DutEdge.previous _ _ _ _ L0) as L1.
     assert (Next:MatchDecodeBus.powered (env (S q))=true).
     { destruct (Nat.eq_dec (S q) k) as [->|];[exact P|exact (proj1 (S0 (S q) ltac:(lia)))]. }
     pose proof (proj1 (stable _ _ _ t _ n L1 ltac:(lia) N C (fun u Y0=>S0 u ltac:(lia)) (proj1 R0))) as Quiescent.
     exact (CsrPathResident.stall _ _ _ _ _ L0 R0 Next Quiescent). }
   split;[exact Stall|].
   intros r q Q. pose proof (S0 q ltac:(lia)) as R0.
   assert (Next:MatchDecodeBus.powered (env (S q))=true).
   { destruct (Nat.eq_dec (S q) k) as [->|];[exact P|exact (proj1 (S0 (S q) ltac:(lia)))]. }
   assert (Reset:word (env q) reset_n_id=1) by exact (proj1 (Z.eqb_eq _ _) (proj1 R0)).
   split;[exact Reset|].
   destruct (StateNextCondition.winner (fst(s q)) r) as [l|] eqn:P0;[exfalso|reflexivity].
   pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as L0.
   destruct (SpecCommit.writes _ _ _ _ _ _ L0 Reset (proj1 (Z.eqb_eq _ _) Next) P0) as [(_&_&E0) _].
   pose proof (DutEdge.previous _ _ _ _ L0) as L1.
   destruct (Frame.at_edge _ _ _ _ L1) as [e H0].
   pose proof (proj1 (proj2 (RobSpan.spec _ _ H0) l) E0) as LL.
   rewrite (Stall q ltac:(lia)) in LL. lia.
Qed.
Lemma interval init env s k h :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k ->
 let j:=last_load s h in
 (0<j<k)%nat /\
 exists t m, WbRobNonzero.allocated_lane s k (RobPhysical.index (fst(s k)) O) t m /\
 (S t<j)%nat /\ Done.count (fst(s(S t)))=0 /\
 (forall q,(S t<=q<k)%nat -> running env s q) /\
 (forall q,(S t<q<k)%nat -> RobSpan.count (fst(s q))=O) /\
 (forall r, SpecCommit.quiet env s r (S t) (Nat.pred k)).
Proof.
 intros P Pow V Bound.
 destruct (CsrPathRowCsr.launched _ _ _ _ _ P V) as [T _].
 destruct V as (B&X&F).
 pose proof (prefix _ _ _ _ h P ltac:(lia)) as U.
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H X) as O1.
 pose proof (proj1 (proj2 (CsrNormalSlotHistory.past _ _ _ _ U ltac:(lia) O1))) as D.
 assert (R:forall q,(last_load s h<=q<k)%nat -> running env s q).
 { intros q Q. destruct (Nat.lt_ge_cases q h).
   - exact (recent _ _ _ _ U O1 q ltac:(lia)).
   - specialize (F q ltac:(lia)). apply andb_true_iff in F as [W _].
     destruct (MatchDecodeBus.reset _ _ _ _ (prefix _ _ _ _ q P ltac:(lia))) as [e [J Z]].
     split.
     + unfold flag,word in W. rewrite (proj2 (Retire.reset_path _ _ _ J Z)) in W.
       destruct (MatchDecodeBus.powered (env q));[reflexivity|discriminate].
     + split;[|exact W]. destruct (Nat.eq_dec q h) as [->|N];[exact (executed _ _ H X)|apply Bound;lia]. }
 split;[lia|]. apply (dispatch _ _ _ _ (last_load s h) P ltac:(lia) D R).
 apply Z.eqb_eq. change (word (env k) reset_n_id=1). unfold word. rewrite (proj2 Pow). reflexivity.
Qed.
Lemma quiet init env s k h r :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k ->
 (0<last_load s h)%nat /\ MatchDecodeBus.powered (env (last_load s h))=true /\
 SpecCommit.quiet env s r (last_load s h) (Nat.pred k).
Proof.
 intros P Pow V Bound.
 destruct (interval _ _ _ _ _ P Pow V Bound) as (J&t&m&_&T&_&R&_&Q).
 split;[lia|]. split;[exact (proj1 (R (last_load s h) ltac:(lia)))|].
 intros q H. apply Q;lia.
Qed.
End CsrPathIqVersionQuiet.
