From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqFastTypeAlu HumaDutNormalBank HumaDutCsrRoute HumaDutCsrNormalMasks
 HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutStqFastTypeNormal
 HumaDutGprOriginMatch HumaDutRefinement HumaDutGprArithmetic HumaDutResultRd
 HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutStqFastTypeStore
 HumaDutPipelineWidth HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutSharedIssue.
From Huma Require Import HumaDutStqFastTypeLink HumaDutStqFastTypeAluVector HumaDutStqFastTypeQNoAVector HumaDutPipelineRob
 HumaDutRobDonePhysical HumaDutCsrPathField HumaDutCsrPathRequest HumaDutCsrPathCommit.
Module PipelineZicsrPorts.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s(S j)).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis Arb:CsrIrq.arbitration old st.
Lemma non_atomic: x mod 128<>47 -> fst (SqNextReplay.selected s j i)<>18.
Proof.
 intros NotA Eq.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 assert (Y:StqFastTypeLink.kind (GprOrigin.source s j i)=18).
 { unfold i in *. destruct j as [|k];[contradiction|].
   rewrite <-(StqFastTypeLink.selected _ _ _ _ _ P I). exact Eq. }
 destruct (Z.eq_dec (x mod 128) 51) as [ALU|Ord].
 - pose proof (proj1 (StqFastTypeAlu.row _ _ _ _ (RobPhysical.index old i) P (or_introl ALU))) as W.
   change (StqFastTypeAluVector.allowed (StqFastTypeLink.kind (GprOrigin.source s j i))=true) in W.
   rewrite Y in W. discriminate.
 - pose proof (PipelineRob.row _ _ _ _ (RobPhysical.index old i) StqFastTypeQNoA.obey
    StqFastTypeQNoA.zero (StqFastTypeQNoA.sent _ _ _) P) as R.
   pose proof (proj1 (R (conj Ord NotA))) as W.
   change (StqFastTypeQNoAVector.allowed (StqFastTypeLink.kind (GprOrigin.source s j i))=true) in W.
   rewrite Y in W. discriminate.
Qed.
Lemma memory: x mod 128<>3 -> x mod 128<>35 -> x mod 128<>47 -> MemStep.contract s j i.
Proof.
 intros NotL NotS NotA.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L I E
   (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X. fold x in X.
 pose proof (CsrPathCommit.positive _ _ _ _ L E) as J.
 destruct (StqFastTypeStore.codes _ _ _ _ i P I ltac:(lia)) as [D B].
 rewrite X,(proj2 (Z.eqb_neq _ _) NotS) in D. rewrite X,(proj2 (Z.eqb_neq _ _) NotL) in B.
 assert (Y:LoadHistory.loads (LoadHistory.key x)=false).
 { destruct (LoadHistory.loads _) eqn:V;[|reflexivity].
   pose proof (StqFastTypeStore.load_opcode _ V). congruence. }
 assert (Z0:StqProtocol.stores (LoadHistory.key x)=false).
 { destruct (StqProtocol.stores _) eqn:V;[|reflexivity].
   pose proof (StqFastTypeStore.store_opcode _ V). congruence. }
 apply (StqFastOrigin.reduce _ _ _ _ _ L I E). unfold StqFastOrigin.contract. cbv zeta.
 rewrite X,Y,Z0,D,B.
 split;[split;[reflexivity|intro G;rewrite G in B;discriminate]|].
 split;[split;[reflexivity|intro G;contradiction (non_atomic NotA G)]|intro G;rewrite G in D;discriminate].
Qed.
Theorem non_memory: x mod 128<>3 -> x mod 128<>35 -> x mod 128<>47 ->
 forall n,(17<=n<=23)%nat -> PhysicalEvent.passes st n.
Proof.
 intros NotL NotS NotA n W.
 pose proof (memory NotL NotS NotA) as Mem.
   pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as active.
   pose proof (proj1 (PipelineWidth.instruction _ _ _ _ L N E)) as M.
   pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot.
   destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) Mem) as [Ld Sq].
   assert (Classes:In n [17;19;20]%nat \/ In n [18;21;22;23]%nat) by (cbn;lia).
   destruct Classes as [Ports|Ports].
   + refine (LoadHistory.trace _ _ _ _ L _ n Ports). intro.
     destruct (LoadTrace.columns st i Slot) as [A1 [A2 A3]].
     change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
     rewrite <- A1, <- A2, <- A3, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
      (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
     exact (LdRefine.on_trace _ _ _ _ L E Arb (fun _=>Ld)).
   + pose proof (SqNormal.refine _ _ _ _ _ L Slot (proj2 (proj2 E)) T Sq) as U.
     exact (StoreBus.step _ _ _ _ L active (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) n Ports).
Qed.
Hypothesis K:CsrPathRequest.candidate x=true.
Theorem passes n:(17<=n<=23)%nat -> PhysicalEvent.passes st n.
Proof.
 pose proof (proj1 (CsrPathRequest.code _) K) as C.
 assert (Op:x mod 128=115).
 { rewrite <-StqFastTypeStore.small. unfold CsrPathField.kind in C.
   destruct C as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. }
 apply non_memory;lia.
Qed.
End Trace.
End PipelineZicsrPorts.
