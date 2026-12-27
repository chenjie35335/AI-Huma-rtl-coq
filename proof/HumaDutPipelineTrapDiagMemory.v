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
From Huma Require Import HumaDutStqFastTypeQFall HumaDutNpc HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRAll HumaDutStqFastTypeQRProof HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQRReady HumaDutPipelineTrapDiagStore HumaDutPipelineTrapDiagPage HumaDutPipelineTrapDecoder.
Module PipelineTrapDiagMemory.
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
Lemma store:tag=16 -> Npc.ty old i=6.
Proof.
 intro W.
 pose proof C as V. unfold PipelineTrapReduced.cause in V. fold old i x tag in V.
 rewrite W in V. cbn [Z.eqb Pos.eqb] in V.
 pose proof (StqFastTypeStore.store_opcode _ (proj1 (proj2 V))) as O.
 pose proof (PipelineTrapStepDemand.clear _ _ _ _ L E N I C (or_introl W)) as Cl.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 pose proof (StqFastTypeReplay.row _ _ _ _ n P) as V0.
 change (StqFastTypeEval.classes (x mod 128) (StqFastTypeLink.kind (GprOrigin.source s j i))
    (StqFastTypeReplay.blocked (GprOrigin.source s j i)=?0)) in V0.
 destruct V0 as [V0 _]. fold i in Cl. rewrite Cl,O in V0.
 change (RobFlags.kind (fst(s j)) i=6).
 pose proof (CsrPathCommit.positive _ _ _ _ L E).
 destruct j;[lia|]. rewrite (PipelineTrapDecoder.kind _ _ _ _ i P B).
 exact (proj1 (Z.eqb_eq _ _) V0).
Qed.
Lemma filled:tag=16 -> PipelineTrapDiag.written env s j<>None.
Proof.
 intro W0. pose proof (store W0) as K.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J N) as NA.
 pose proof (FrontRetired.pending _ _ _ _ J NA) as U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J NA U) as (D&C0&_).
 destruct (StqFastTypeQOwned.selected _ _ _ _ _ i L E D (le_n _)) as (a&b&A&P).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D NA (proj1 (StqFastTypeQRProof.maintained _ _ _ _ J D NA C0))) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D NA Ready) as Q.
 destruct (StqFastTypeQOwned.physical _ _ _ _ _ _ _ J P K) as [X [W _]].
 pose proof (StqFastTypeQLaunch.reduce _ _ _ _ _ L E D NA (StqFastTypeQRReady.prepare _ _ _ _ _ L E D NA Ready Q)) as R.
 destruct (R i (le_n _) (proj2 (proj2 E)) a b P W) as (I0&Z0&M&V0).
 pose proof (proj1 P) as Co. pose proof (proj1 (proj2 P)) as F. pose proof (proj1 (proj2 (proj2 P))) as Y.
 destruct (StqFastTypeQFall.event _ _ _ _ _ _ _ L E (le_n _) I K Co F) as (p&B&V&V1&[X0|X0]).
 - specialize (Z0 p B (conj V V1)). congruence.
 - destruct (RobPhysical.event _ _ _ _ _ L E) as [_ [_ [_ Z1]]].
   pose proof (PipelineTrapDiagStore.fired _ _ (proj1 (Z1 i (le_n _))) X0) as H.
   destruct Co as [_ [Run Free]]. fold old in H,Run,Free. fold n in H,Run,Free.
   assert (T:forall r,(p<r<=j)%nat -> last s r n<>None).
   { induction r as [|r IH];[lia|]. intros Hr. cbn [last]. unfold keep,SqNextUpdate.running.
     rewrite (WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ r J ltac:(lia)) (proj1 (Run r ltac:(lia)))),(Free r ltac:(lia)).
     cbn [negb andb]. destruct (drive (fst(s r)) n) eqn:Y0;[discriminate|].
     assert (p<>r) by (intro X1;subst r;contradiction).
     exact (IH ltac:(lia)). }
   exact (T j ltac:(lia)).
Qed.
Definition tval:=
 if (tag=?16)||(tag=?32) then PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j)
 else if (tag=?2)||(tag=?64) then True
 else if tag=?128 then PipelineTrapDiag.illegal env s j else FtqPcRead.pc old=0.
Definition report:=PipelineTrapRouting.valid s j /\ PipelineTrapRouting.vector s j mod 4=0 /\
 (tag<>2048 -> EpcStep.even old) /\ PipelineTrapReduced.cause env s j /\ tval /\ Seip.stable (env j) old.
Lemma value:PipelineTrapDiag.tval env s j <-> tval.
Proof.
 unfold PipelineTrapDiag.tval,tval. fold old i tag x.
 destruct (Z.eqb_spec tag 32) as [T|T].
 - rewrite T. pose proof (PipelineTrapDiagPage.filled _ _ _ _ L E N I C T) as D. destruct (PipelineTrapDiag.written env s j);[cbn [get_or Z.eqb Pos.eqb orb];split;congruence|contradiction].
 - destruct (Z.eqb_spec tag 16) as [V|V];[rewrite V;pose proof (filled V) as D;destruct (PipelineTrapDiag.written env s j);[cbn [get_or Z.eqb Pos.eqb orb];split;congruence|contradiction]|reflexivity].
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
End PipelineTrapDiagMemory.
