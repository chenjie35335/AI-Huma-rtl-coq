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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutCapture.
Import Frame Bus Capture.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadHistory.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutStq HumaDutGprOrigin HumaDutStqProtocol HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqTrace HumaDutSqNextPermit HumaDutSqNormal
 HumaDutUpstream HumaDutSlotsBank2 HumaDutCapture2.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutFrontRetired
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutOrdinaryEntry
 HumaDutFaultData.
From Huma Require Import HumaDutPipelineStorePorts HumaDutNpcDeepTagUnited
 HumaDutStqFastTypeQBSingleChecker HumaDutSqGates HumaDutSqPrefix HumaDutStq HumaDutSqNextPermit.
From Huma Require Import HumaDutSequential HumaDutSqNextReplay HumaDutLdStep HumaDutLdEnable
 HumaDutLdRefine HumaDutLoadTrace HumaDutCapture3.

From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineWidth HumaDutPipelineStore
 HumaDutPipelineAddress HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutSharedIssue HumaDutStqFastTypeQNoA
 HumaDutStqFastTypeStore HumaDutStqFastTypeNormal HumaDutStqFastTypeQBHeldChecker
 HumaDutStoreRetirement HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutIrqExact HumaDutFaultData.
From Huma Require Import HumaDutStqFastTypeQBSingleFinal HumaDutStoreSingle HumaDutStqFastSingle
 HumaDutStqFastOutputs HumaDutStqFastCode HumaDutFetchLine HumaDutLoadFetch HumaDutCsrEvent
 HumaDutUpstream HumaDutSequential HumaDutMatchSource HumaDutMemStep HumaDutChecker HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutPipelineRegular HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe HumaStore.
From Huma Require Import HumaDutNpc HumaDutStqStaWitness HumaDutStqStaHistory.
Module PipelineStoreControl.
Import StqProtocol.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma N:StqFastTypeQNoA.rv32im s j.
Proof. intros a b U;apply N0;lia. Qed.
Lemma F:word old 89879=0.
Proof. exact (PipelineRegular.store_quiet _ _ _ _ L E N0 T K). Qed.
Lemma raw:LoadFetch.raw st i=x.
Proof. exact (PipelineStoreMasks.raw _ _ _ _ L E N). Qed.
Lemma decoded : MatchReplay.dispatched s j i=x /\ Npc.ty old i=6.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 pose proof (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N))) as U.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L B E U) as Y. fold x in Y.
 split;[exact Y|].

 pose proof (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ i L B E T U)) as Z.
 rewrite Y in Z. unfold old. rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)).
 exact (proj2 Z (StqFastTypeStore.store_opcode _ K)).
Qed.
Theorem enable : DutTrace.signal st 103987 1 1.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 destruct (decoded) as [Y Ty]. fold old i x in Y,Ty.

 assert (S0:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by now rewrite Y.
 pose proof (NpcDeepTagUnited.ordinary _ _ _ _ _ L E T S0 N
      (FrontRetired.pending _ _ _ _ P (StqFastTypeQNoA.plain _ _ _ _ P N))) as U.
 destruct (proj1 (SqNextPermit.on_trace _ _ _ _ _ P J) U) as (B & Q & M).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (G:SqNormal.decode_ok old st i).
 { unfold SqNormal.decode_ok,raw_key. rewrite raw,K,Ty. split;[reflexivity|discriminate]. }
 pose proof (SqNormal.decoded old st i (proj2 (proj2 E)) G) as W.
 unfold raw_key in W. rewrite raw,K in W.
 change (SqGates.before old (S i)=true) in B. rewrite SqPrefix.group,W in B.
 cbn [negb orb] in B. apply andb_true_iff in B as [O Z].
 pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_en_checked st_en_ff)) as En.
 change (DutTrace.signal st 103987 1 (prior old i st_en st_en_in)) in En.
 destruct (StqTrace.on_trace _ _ _ _ i P J) as (_ & X & _).
 pose proof (StqProtocol.decoded _ _ _ _ _ P J) as Y0.
 fold old i in X,Y0,Q,M. rewrite X,Y0 in En.
 unfold committing,Stq.flush,flag in En. rewrite W,F in En.
 unfold permitted in En. rewrite (SqPrefix.ready_eq d old H i J),Q,
  (andb_comm (SqGates.aligned old i)),Z,O in En.
 destruct M as [M|M];rewrite M in En;[exact En|rewrite orb_true_r in En;exact En].
Qed.
Theorem masks:StqFastTypeQBSingleChecker.masks old st i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ O N) as H.
 pose proof (FrontRetired.pending _ _ _ _ O H) as Pending.
 assert (U:stores (raw_key st i)=true) by (unfold raw_key;now rewrite raw).
 assert (V:StqStaWitness.width_path env s j (StqTrace.qid old i) (LoadFetch.raw st i)).
 { rewrite raw,<-(proj1 decoded). apply (StqFastTypeQBSingleFinal.width _ _ _ _ _ L E H Pending T).
   rewrite (proj1 decoded). exact K. }
   pose proof (proj1 (StqTrace.on_trace _ _ _ _ _ O I)) as Q.
   destruct (StqFastCode.decoded _ _ _ _ _ _ O Q U V) as (B&_&CodeOK&X).
   destruct (StqFastOutputs.on_trace _ _ _ _ _ O I) as (Mask&_&Full&Low).
   pose proof (proj1 (proj2 (StqFastSingle.captures _ _ _ _ L))) as Size.
   fold old st i in B,CodeOK,X,Mask,Full,Low,Size. unfold raw_key in *.
   unfold StqFastTypeQBSingleChecker.masks,raw_key. cbv zeta.
   refine (conj B (conj CodeOK (conj X (conj _ _)))).
   + rewrite <- X. exact Size.
   + rewrite Mask,X. split.
     * unfold MemStep.mask,bits. destruct (8227 =? LoadHistory.key (LoadFetch.raw st i)),(4131 =? LoadHistory.key (LoadFetch.raw st i));reflexivity.
     * split.
       -- unfold bits. destruct (8227 =? LoadHistory.key (LoadFetch.raw st i)),(4131 =? LoadHistory.key (LoadFetch.raw st i));reflexivity.
       -- intro R. destruct (HumaStore.aligned_lanes _ _ R) as (Y&_&_&Z&P&_).
          rewrite Low,Full,P,<- X,Y,Z. replace (8*2^StqTrace.func old (StqTrace.qid old i)/8)
            with (2^StqTrace.func old (StqTrace.qid old i )) by (symmetry;rewrite Z.mul_comm,Z.div_mul by lia;reflexivity). auto.
Qed.
Definition controls:=
 let q:=StqTrace.qid old i in let off:=StqTrace.pa old q mod 4 in
 DutTrace.signal st 103987 1 1 /\ StqFastTypeQBSingleChecker.masks old st i /\
 (HumaStore.aligned (StqTrace.func old q) off ->
 StqFastOutputs.aligned_data old i=
 Z.shiftl (StqTrace.operand old q mod 2^(bits (LoadHistory.key x))) (8*off)).
Theorem retired:controls.
Proof.
 refine (conj enable (conj masks _)). intro A.
 pose proof (proj1 (proj2 (StqFastOutputs.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)
   (proj1 (Slots.on_trace _ _ _ _ L))))) as D.
 fold old in D. destruct masks as (_&_&W&_). unfold raw_key in W. rewrite raw in W.
 rewrite D,(PipelineStoreStrobe.packed _ _ _ A),W;[reflexivity|].
 unfold StqTrace.operand,StqTrace.ff. apply Z.mod_pos_bound;lia.
Qed.
End Report.
End PipelineStoreControl.
