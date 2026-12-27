From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutLdEnable.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepFault HumaDutPipelineTrapBackReduced
 HumaDutStqFastTypePf HumaDutRobFlags HumaDutDest HumaDutCsrPathCommit HumaDutStqProtocol HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineTrapDiagLoad HumaDutPipelineTrapDiagHistory HumaDutPipelineTrapDiagPorts HumaDutPipelineTrapDiag HumaDutSqNextUpdate HumaDutPipelineTrapStepDemand HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineTrapRouting HumaDutSeip HumaDutEpcStep HumaDutFtqPcRead.
Module PipelineTrapDiagPage.
Import PipelineTrapDiagHistory PipelineTrapDiagPorts.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let n:=RobPhysical.index old i.

Hypothesis I:CsrIrq.taken old=false.
Hypothesis C:PipelineTrapReduced.cause env s j.
Let tag:=word old 89888.
Lemma filled:tag=32 -> PipelineTrapDiag.written env s j<>None.
Proof.
 intro W.
 destruct (PipelineTrapStepDemand.by_opcode _ _ _ _ L E N I C W) as (Tag&t&m&O&A&D&p&P&Clear&Cause&_).
 fold old i n in Tag,O,A,P,Cause,D.
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L0 N) as B.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (_&J&_). destruct O as [[_ [Run U]] _].
 assert (Lp:=WbRobRetained.prefix _ _ _ _ p L0 ltac:(lia)).
 assert (Bp:StqFastTypeQPlain.no_atomic s p) by (intros a b H;apply B;lia).
 assert (Ap:WbRobNonzero.allocated_lane s p n t m).
 { destruct A as [[T0 [Y _]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. apply U;lia. }
 destruct Cause as [Y|Y].
 - exfalso. exact (PipelineLoadPfExclusive.only _ _ _ _ _ _ _ Lp Bp J Ap D Y).
 - destruct (Frame.at_edge _ _ _ _ Lp) as [d H].
   pose proof (PipelineTrapDiagLoad.fired _ _ _ H J Y) as V.
   assert (R:forall r,(p<r<=j)%nat -> last s r n<>None).
   { induction r as [|r IH];[lia|]. intros Hr. cbn [last]. unfold keep,SqNextUpdate.running.
     rewrite (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L0 ltac:(lia)) (proj1 (Run r ltac:(lia)))),(U r ltac:(lia)).
     cbn [negb andb]. destruct (drive (fst(s r)) n) eqn:F;[discriminate|].
     assert (p<>r) by (intro X;subst r;contradiction).
     exact (IH ltac:(lia)). }
   exact (R j ltac:(lia)).
Qed.
Definition tval:=
 if tag=?32 then PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j)
 else if tag=?16 then get_or (PipelineTrapDiag.written env s j) x=PipelineDataEffective.address env s j
 else if (tag=?2)||(tag=?64) then True
 else if tag=?128 then PipelineTrapDiag.illegal env s j else FtqPcRead.pc old=0.
Definition report:=PipelineTrapRouting.valid s j /\ PipelineTrapRouting.vector s j mod 4=0 /\
 (tag<>2048 -> EpcStep.even old) /\ PipelineTrapReduced.cause env s j /\ tval /\ Seip.stable (env j) old.
Lemma value:PipelineTrapDiag.tval env s j <-> tval.
Proof.
 unfold PipelineTrapDiag.tval,tval. fold old i tag x.
 destruct (Z.eqb_spec tag 32) as [T|T].
 - rewrite T. pose proof (filled T) as D. destruct (PipelineTrapDiag.written env s j);[cbn [get_or Z.eqb Pos.eqb orb];split;congruence|contradiction].
 - destruct (Z.eqb_spec tag 16) as [V|V];[rewrite V;reflexivity|reflexivity].
Qed.
End Report.
Section Full.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) (fst(s j)) (Slots.slot (env(S j))).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis I:CsrIrq.taken (fst(s j))=false.
Theorem equivalent:PipelineTrapDiag.report env s j <-> report env s j.
Proof.
 unfold PipelineTrapDiag.report,report. split;intros (A&B&D&K&V&U);
 [exact (conj A (conj B (conj D (conj K (conj (proj1 (value _ _ _ _ L E N I K) V) U)))))|
  exact (conj A (conj B (conj D (conj K (conj (proj2 (value _ _ _ _ L E N I K) V) U))))) ].
Qed.
End Full.
End PipelineTrapDiagPage.
