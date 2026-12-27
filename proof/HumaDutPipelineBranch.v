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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins HumaDutStqFastTypeFlow HumaDutStqFastTypeFault HumaDutStqFastTypeLink.
From Huma Require Import HumaDutPipelineDut.
Import PipelineDut.
From Huma Require Import HumaDutPipelineRob.
From Huma Require Import HumaDutStqFastTypeReplay HumaDutNpcDeepVector HumaDutNpcDeepRaw
 HumaDutStqFastTypeNormal HumaDutLdEnable HumaDutNpc.
From Huma Require Import HumaDutPipelineClass HumaDutPipelineLoad HumaDutFrontRetired
 HumaDutSharedIssue HumaDutNpcDeepLdControl HumaDutStqFastTypeQNoA HumaDutStqFastOrigin
 HumaDutStqFastTypeStore HumaDutMemStep HumaDutModeNextPolicy HumaDutNoWrite HumaDutIrqPolicy
 HumaDutNpcDeepJalRecNext HumaDutNpcDeepJalRecOperands HumaDutNpcDeepRecord HumaDutNpcDeepRob
 HumaDutNpcDeepQueue HumaDutNpcDeepJointIsolation HumaDutRobDoneExecute HumaDutRobDoneIssueData
 HumaDutRobDoneProgress HumaDutRobDonePhysical HumaDutDirectTrap HumaDutRedirectStep HumaDutSeqTotal
 HumaDutNpcFetch HumaDutCsrEvent HumaDutCsrIrq HumaDutIrqExact HumaDutPipelineWidth
 HumaDutSeqCompare HumaDutPclenSharedNext HumaDutNpcDeepDecision HumaDutNpcDeepRelay.
From Huma Require Import HumaDutLdStep HumaDutCapture0 HumaDutMatchRobPath.
Module PipelineBranch.
Import NpcDeepRob.
Definition supported x :=
 NpcDeepVector.legal (x mod 128) /\ valid (NpcDeepRaw.classify (x mod 128)) x.
Definition operands env s j i st :=
 forall k l, NpcDeepRecord.source s j (fst(s j)) i (S k) l ->
 flag (fst(s k)) (RobExecute.issued l)=true ->
 RobIssueData.source (fst(s k)) l=RobProgress.address (fst(s j)) (Z.of_nat i) ->
 NpcDeepJalRecOperands.route env s j i k l st.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:NpcDeepVector.legal (x mod 128).
Lemma classify : Npc.ty old i=NpcDeepRaw.classify (x mod 128) /\ Npc.ctl old i=true.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 exact (PipelineClass.control _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
   (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N))) T K).
Qed.
Lemma outside : Npc.ty old i<>5 /\ Npc.ty old i<>6 /\ Npc.ty old i<>18 /\
 Npc.ty old i<>14 /\ Npc.ty old i<>15.
Proof.
 rewrite (proj1 classify). unfold NpcDeepRaw.classify.
 destruct (x mod 128=?99),(x mod 128=?103);repeat split;discriminate.
Qed.
Lemma memory : MemStep.contract s j i.
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 destruct outside as (A&B&C&_).
 pose proof (proj1 (SqNextReplay.event _ _ _ _ i L E)) as Q. fold old in Q.
 rewrite Q in A,B,C.
 assert (Y:LoadHistory.loads (LoadHistory.key x)=false).
 { destruct (LoadHistory.loads _) eqn:V;[|reflexivity].
   pose proof (StqFastTypeStore.load_opcode _ V) as D.
   unfold NpcDeepVector.legal in K. lia. }
 assert (Z0:StqProtocol.stores (LoadHistory.key x)=false).
 { destruct (StqProtocol.stores _) eqn:V;[|reflexivity].
   pose proof (StqFastTypeStore.store_opcode _ V) as D.
   unfold NpcDeepVector.legal in K. lia. }
 apply (StqFastOrigin.reduce _ _ _ _ _ L I E). unfold StqFastOrigin.contract. cbv zeta. fold x.
 rewrite Y,Z0,(proj2 (Z.eqb_neq _ _) A),(proj2 (Z.eqb_neq _ _) B).
 split;[split;[reflexivity|contradiction]|].
 split;[split;[reflexivity|contradiction]|contradiction].
Qed.
Lemma mode : ModeNextPolicy.route old st i.
Proof.
 pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [A B].
 unfold ModeNextPolicy.route. rewrite A,B.
 assert (W:NoWrite.insn old i=x).
 { unfold x,old,i in *. destruct j as [|h].
   - destruct E as [_ [R _]]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
     discriminate (Retire.unique _ _ _ _ _ R F).
   - exact (MatchReplay.exact_word _ _ _ _ (Slots.slot (env (S (S h)))) (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))). }
 unfold ModeNextPolicy.decoded. rewrite W.
 assert (Y:ModeNextPolicy.role old i<>14 /\ ModeNextPolicy.role old i<>15).
 { unfold ModeNextPolicy.role. destruct (Nat.eqb i 0) eqn:D;[|split;discriminate].
   apply Nat.eqb_eq in D. rewrite <-D.
   exact (proj2 (proj2 (proj2 outside))). }
 unfold NpcDeepVector.legal in K. split;split;intro H;try tauto;rewrite H in K;cbn in K;lia.
Qed.
Lemma jal : x mod 128=111 -> valid (NpcDeepRaw.classify (x mod 128)) x /\ operands env s j i st.
Proof.
 intro J. rewrite J. split;[split;discriminate|].
 intros k l _ _ _. unfold NpcDeepJalRecOperands.route. cbv zeta.
 destruct (NpcDeepRob.decoded _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E (proj2 classify)) as (_&D&_).
 fold old in D. rewrite <-D,(proj1 classify),J. exact I.
Qed.
Hypothesis A:CsrIrq.arbitration old st.
Hypothesis F:word old 89879=0.
Hypothesis Iso:NpcDeepJointIsolation.partial s j (RobPhysical.index old i).
Hypothesis V:valid (NpcDeepRaw.classify (x mod 128)) x.
Hypothesis O:operands env s j i st.
Lemma path : SharedIssue.paths env s j old st i.
Proof.
 apply (NpcDeepJalRecNext.reduce _ _ _ _ L E). right.
 refine (conj T (conj F (conj (proj2 classify) (conj N (conj Iso (conj _ O)))))).
 change (valid (Npc.ty old i) (NpcDeepQueue.decoded env s j i)). unfold NpcDeepQueue.decoded. rewrite <- (MatchRobPath.exact_word _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 rewrite (proj1 classify). exact V.
Qed.
Lemma successor : Npc.target old i=SeqTotal.successor old st i.
Proof.
 assert (B:IrqPolicy.arbitration old st) by
  exact (conj (proj1 (IrqExact.presence_iff _ _ _ _ i L E) (proj1 A)) (proj2 A)).
 pose proof (SharedIssue.reduce _ _ _ _ L E B mode
   (fun _=>proj1 (PipelineWidth.instruction _ _ _ _ L N E)) (fun _=>memory) path) as R.
 unfold IrqPolicy.paths,DirectTrap.paths,RedirectStep.paths in R.
 pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [X Y].
 fold old st i in R. rewrite X,Y,F,(proj2 classify) in R. exact R.
Qed.
Theorem checker24 : PhysicalEvent.passes st 24.
Proof.
 apply (PhysicalPc.on_trace _ _ _ _ L). intro Act. fold st in Act.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof T as U. unfold LdEnable.trap in U. apply orb_false_iff in U as [X Y].
 assert (Z1:word st 208728=0).
 { apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H Act),<-(proj1 A). exact X. }
 assert (Z2:word st 99521=0).
 { apply (LdStep.zero d st H 99521 831 429 ltac:(vm_compute;auto)).
   rewrite <-(proj2 A X). exact Y. }
 assert (P:SeqTotal.paths old st i).
 { unfold SeqTotal.paths. rewrite Z1,Z2,F,(proj2 classify). exact successor. }
 unfold PhysicalPc.result.
 rewrite (Capture.previous _ _ _ _ _ _ _ L pc_ff),(Capture.previous _ _ _ _ _ _ _ L nextpc_ff).
 exact (NpcFetch.flow _ _ _ _ L E (CsrIrq.event _ _ _ _ L A) (SeqTotal.refine _ _ _ _ L Act P)).
Qed.
End Control.
End PipelineBranch.
