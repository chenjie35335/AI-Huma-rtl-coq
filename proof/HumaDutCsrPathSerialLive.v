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
From Huma Require Import HumaDutPipelineSlotTrace.
Module CsrPathSerialLive.
Import CsrNormalSlotMux CsrNormalSlotGate CsrNormalSlotHistory WbRobRetained CsrPathRowHistory.
Lemma enabled d st : observed d st -> flag st 53168=true -> flag st 89879=false.
Proof.
 intros H X. assert (A:atwidth (ReadZero.L 89879 287 110) 1) by (vm_compute;auto).
 assert (Y:PhysicalGuard.read d st 53168 (negb (flag st 89879))).
 { apply (compute _ _ H 53168 1 288 67 (VExprUniOp VUniNot (node 89879)) _ ltac:(vm_compute;reflexivity)).
   pose proof (tap_bit _ _ H _ _ _ A) as B.
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B.
   cbn [id] in B. rewrite B. destruct (flag st 89879);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ Y) in X. exact (proj1 (negb_true_iff _) X).
Qed.
Lemma executed d st : observed d st -> flag st 52768=true -> flag st 89879=false.
Proof.
 intro H.
  pose proof (CsrIrq.land _ _ H 52765 295 38 236702 53168 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 236702 849 730 ltac:(vm_compute;auto))
    (tap_bit _ _ H 53168 288 67 ltac:(vm_compute;auto))) as X.
  pose proof (CsrIrq.land _ _ H 52768 296 94 52765 52767 _ _ ltac:(vm_compute;reflexivity)
    X (tap_bit _ _ H 52767 110 376 ltac:(vm_compute;auto))) as Y.
  rewrite (ReadRoute.bit_value _ _ _ _ Y),!andb_true_iff. intro E. exact (enabled _ _ H (proj2 (proj1 E))).
Qed.
Lemma received d st : observed d st -> load st=true -> flag st 89879=false.
Proof.
 intros H X. rewrite (CsrNormalIssue.accepted _ _ H) in X.
 pose proof (CsrIrq.land _ _ H 52770 504 892 53168 16328 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 53168 288 67 ltac:(vm_compute;auto))
   (tap_bit _ _ H 16328 504 461 ltac:(vm_compute;auto))) as A.
 pose proof (CsrIrq.land _ _ H 52775 507 242 52770 52774 _ _ ltac:(vm_compute;reflexivity)
   A (tap_bit _ _ H 52774 415 26 ltac:(vm_compute;auto))) as B.
 unfold CsrNormalIssue.handshake in X. rewrite (ReadRoute.bit_value _ _ _ _ B),!andb_true_iff in X.
 exact (enabled _ _ H (proj1 (proj1 (proj1 X)))).
Qed.
Lemma survived d st a ex b :
 observed d st -> observed a st -> DutEdge.updates a st ex -> PhysicalGuard.read d st 2 b ->
 occupied ex=true -> flag st 89879=false.
Proof.
 intros H J U R Q.
  pose proof (tap_bit _ _ H 52777 509 441 ltac:(vm_compute;auto)) as L.
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y.
  pose proof (CsrIrq.land _ _ H 52779 356 151 52768 52778 _ _ ltac:(vm_compute;reflexivity)
    Y (tap_bit _ _ H 52778 355 260 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.lor _ _ H 52780 511 481 52779 52777 _ _ ltac:(vm_compute;reflexivity) P L) as V.
  assert (T:good d st 1 (node 52780)
    (Z.b2z (flag st 52768 && flag st 52778 || load st))).
  { split;[destruct (flag st 52768 && flag st 52778 || load st);cbn;lia|exact V]. }
  assert (Z0:good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H 329599 513 552 1 2 (node 52780) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as X.
  pose proof (CsrNormalBuffer.sample d st H a ex 236702 1 329599 849 730 513 552 _ J U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X) as W.
  unfold occupied,flag in Q. rewrite W in Q.
  destruct b;[|discriminate Q].
  destruct (load st) eqn:D;[exact (received _ _ H D)|].
  apply (executed _ _ H). destruct (flag st 52768);[reflexivity|discriminate Q].
Qed.
Lemma recent init env s j : DutTrace.legal init env s j ->
 occupied (fst(s j))=true ->
 forall q,(last_load s j<=q<j)%nat -> running env s q.
Proof.
 intros L V q Q. destruct j as [|j];[lia|].
 unshelve refine (let H:=PipelineSlotTrace.trace (DutTrace.legal init env s)
   (fun p=>occupied (fst(s p))) (fun p=>load (fst(s p))) (running env s)
   (fun p=>load (fst(s p))=true) (fun p=>load (fst(s p))=false)
   (fun k p=>k=last_load s p) (DutEdge.previous init env s) _ (S j) L ltac:(lia) V in _).
 2: { destruct H as (k&_&_&D&R&_). apply R. now rewrite D. }
 clear Q V L q j. intros j L O1. unfold PipelineSlotTrace.update.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H R]].
 destruct (CsrNormalSlotGate.next _ _ H _ _ _ J U R O1) as [B [C _]].
 split.
 - destruct j;[|lia]. rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in B. discriminate.
 - split.
   + split;[exact B|]. split;[exact (survived _ _ _ _ _ H J U R O1)|].
     unfold flag,word. rewrite (proj2 (Retire.reset_path _ _ _ H R)),B. reflexivity.
   + cbn [last_load]. destruct (load _) eqn:X.
     * left. split;[reflexivity|]. split;reflexivity.
     * destruct C as [C|C];[discriminate|]. right. split;[reflexivity|]. split;[exact C|]. split;[reflexivity|auto].
Qed.
(* A previously interrupted CSR may still have we_q high on the RV32
   snapshot. Exclude only a flush after its FU slot, before retirement. *)
Definition clean (s:nat->IFF) k old i :=
 RobFlags.kind old i=7 -> CsrNormalBuffer.valid old=true ->
 CsrPathLink.unflushed s (CsrNormalHistory.last s k) k.
Lemma before init env s k h :
 DutTrace.legal init env s k -> MatchDecodeBus.powered (env k)=true ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k ->
 RobFlags.kind (fst(s k)) O=7 /\
 exists u p, WbRobNonzero.allocated_lane s k (RobPhysical.index (fst(s k)) O) u p /\
   CsrPathRowIssue.route s u p (last_load s h) O.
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
 exact (CsrPathSerialOwner.identify _ _ _ (last_load s h) _ P ltac:(lia) D R Pow).
Qed.
Lemma trace init env s k i h :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in
 Priority.event (env k) (env (S k)) old i ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k ->
 RobFlags.kind old i=7 /\
 exists u p, WbRobNonzero.allocated_lane s k (RobPhysical.index old i) u p /\
   CsrPathRowIssue.route s u p (last_load s h) O.
Proof.
 intros L old E V Bound.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Pow:MatchDecodeBus.powered (env k)=true).
 { pose proof (proj2 (proj1 (proj2 E))) as M. change (sfind 2 (env k)=value 1 1) in M.
   unfold MatchDecodeBus.powered,flag,word. rewrite M. reflexivity. }
 destruct (before _ _ _ _ _ P Pow V Bound)
  as [K G]. fold old in K,G.
 destruct (Frame.at_edge _ _ _ _ P) as [d0 H0]. fold old in H0.
 pose proof (proj2 (RobSpan.spec _ _ H0)) as Mask.
 pose proof (proj1 (Mask i) (proj2 (proj2 E))) as I.
 assert (E0:Priority.event (env k) (env (S k)) old O).
 { split;[exact (proj1 E)|]. split;[exact (proj1 (proj2 E))|apply (proj2 (Mask O));lia]. }
 pose proof (proj2 (proj2 (CsrPathHead.event _ _ _ _ O L ltac:(lia) E0 K))) as Count.
 fold old in Count. replace i with O by lia. exact (conj K G).
Qed.
Definition witness s k x :=
 CsrPathRequest.candidate x=true -> CsrPathRequest.write x=true ->
 exists h, CsrPathWindow.live s h k /\ CsrPathLink.unflushed s h k.
Lemma complete init env s k i x :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in
 Priority.event (env k) (env (S k)) old i ->
 witness s k x -> CsrPathLink.complete s k old i x.
Proof.
 intros L old E D A B. destruct (D A B) as (h&V&R).
 split;[exact (proj1 (trace _ _ _ _ _ _ L E V R))|exists h;tauto].
Qed.
Theorem issue init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in
 Priority.event (env k) (env (S k)) old i -> clean s k old i ->
 CsrPathClassHistory.issue s k old i.
Proof.
 intros L old E C K t m A h [V Q0].
 assert (Bound:CsrPathLink.unflushed s h k).
 { destruct Q0 as [[Y W]|Y];[|exact Y].
   rewrite Y. exact (C K (CsrPathWindow.persist _ _ _ _ _ (DutEdge.previous _ _ _ _ L) V W)). }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (trace _ _ _ _ _ _ L E V Bound)
  as (_&u&p&G&row&[Z [_ Take]]&Put).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A G) as [<- <-].
 exists row. exact (conj Z (conj Put Take)).
Qed.
End CsrPathSerialLive.
