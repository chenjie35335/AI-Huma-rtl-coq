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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutContNextSame HumaDutMatchSource HumaDutMatchFront
 HumaDutMatchFtqRead HumaDutPclenShared HumaDutMatchDiagJoint HumaDutMatchDiagVa
 HumaDutMatchDiagField HumaDutMatchDiagTrace HumaDutMatchDiagAll HumaDutStq HumaDutEnvironment.
From Huma Require Import HumaDutPipelineExtend HumaDutPipelineLanes
 HumaDutStqFastTypeQNoA HumaDutContAdjacent HumaDutFrontRetired HumaDutFrontPacket
 HumaDutFrontOrigin HumaDutFrontSweep HumaDutMatchFtqEdge HumaDutMatchDiag.
Module PipelineAdjacent.
Import MatchFtqRead.
Section Cycle.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Lemma issued i : (i<8)%nat -> rst st=true -> EdgeRetire.rob_valid st i=1 ->
 exists k,MatchSource.provenance_at env s j i=MatchFront.Sent k.
Proof.
 intros I R V.
 destruct (PipelineExtend.extend _ _ _ _ _ L N I R V) as (e&u&K&M&E&A&D).
 pose proof (DutEdge.previous _ _ _ _ K) as P.
 pose proof (FrontRetired.active _ _ _ _ K) as T. cbv zeta in T. rewrite A in T.
 specialize (T E (FrontRetired.history _ _ _ _ P M)).
 destruct (Stq.on_trace _ _ _ _ P) as [d [H U]].
 pose proof (proj1 (MatchFtqRead.read _ _ _ H U I)) as Q.
 destruct (FrontPacket.known _ _ _ _ _ P Q (FrontRetired.initialized _ _ _ _ _ P T))
  as (h&B&W).
 apply (FrontOrigin.sent _ _ _ _ _ L). exists h. split;[exact B|].
 unfold MatchFront.cycle in *. rewrite (proj1 (D h ltac:(lia))),(proj1 (D j (le_n j))) in W. exact W.
Qed.
Lemma lane_pc i:(i<8)%nat -> rst st=true -> EdgeRetire.rob_valid st i=1 ->
 cur st i=ContAdjacent.at_pc env s j i /\ Npc.step st i=4.
Proof.
 intros I R V. destruct (issued i I R V) as [k K].
 split.
 - destruct (ContGate.context _ _ _ _ L) as [d [_ [_ S0]]]. fold st in S0. rewrite R in S0.
   pose proof (proj1 (MatchDiagJoint.reduction _ _ _ _ i 1 L I ltac:(lia))
     (PipelineLanes.ports _ _ _ _ L N i I 1%nat ltac:(lia)) (conj S0 V)) as Q.
   cbn [MatchDiagJoint.checks] in Q. unfold MatchDiagJoint.selected in Q.
   rewrite (MatchSource.recorded _ _ _ _ _ L) in Q.
   symmetry. unfold cur. rewrite (proj1 (NpcCert.table _ _ I)).
   revert Q. do 8 (destruct i;[exact (fun X=>X)|]). lia.
 - unfold Npc.step,st. rewrite (PclenShared.fixed _ _ _ _ _ _ L I K). reflexivity.
Qed.
Definition link i :=
 rst st=true -> active st (S i)=true ->
 if Npc.ctl st i then cur st (S i)=Npc.target st i
 else if ftq st i =? ftq st (S i) then lane st (S i)=lane st i+1
 else cur st (S i)=(cur st i+4) mod 2^32.
Lemma prior i:(i<7)%nat -> active st (S i)=true ->
 EdgeRetire.rob_valid st i=1 /\ EdgeRetire.rob_valid st (S i)=1.
Proof.
 intros I A. apply Z.eqb_eq in A. split;[|exact A].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (ContPrefix.preceding d st H (S i) i ltac:(lia) ltac:(lia) A).
Qed.
Theorem reduce i:(i<7)%nat -> (ContAdjacent.path env s j i <-> link i).
Proof.
 intro I. unfold ContAdjacent.path,link. cbv zeta. fold st.
 assert (A:rst st=true -> active st (S i)=true ->
   (if Npc.ctl st i then ContAdjacent.at_pc env s j (S i)=Npc.target st i
    else ContAdjacent.sequential env s j i) <->
   (if Npc.ctl st i then cur st (S i)=Npc.target st i
    else if ftq st i =? ftq st (S i) then lane st (S i)=lane st i+1
    else cur st (S i)=(cur st i+4) mod 2^32)).
 { intros R V. destruct (prior _ I V) as [X Y].
   destruct (issued i ltac:(lia) R X) as [k K].
   unfold ContAdjacent.sequential. cbv zeta. fold st.
   rewrite K, (proj1 (lane_pc i ltac:(lia) R X)),(proj1 (lane_pc (S i) ltac:(lia) R Y)).
   destruct (Npc.ctl st i);[reflexivity|]. destruct (ftq st i =? ftq st (S i)) eqn:H;
    match goal with H:_ = ?v |- (if ?b then _ else _) <-> _ => change (b=v) in H;rewrite H end;intuition. }
 split;intros B R V;[apply (proj1 (A R V))|apply (proj2 (A R V))];exact (B R V).
Qed.
Theorem ports i:(i<7)%nat -> (diagnostic st (73+i) <-> link i).
Proof.
 intro I. rewrite <- (reduce i I). unfold st. rewrite (ContSame.on_trace _ _ _ _ i L I).
 unfold ContSame.transition,ContSame.local_target,ContAdjacent.path. fold st.
 assert (A:rst st=true -> active st (S i)=true ->
  (cur st (S i)=(if Npc.ctl st i then Npc.target st i else Npc.advance st i) <->
   (if Npc.ctl st i then ContAdjacent.at_pc env s j (S i)=Npc.target st i
    else ContAdjacent.sequential env s j i))).
 { intros R V. destruct (prior _ I V) as [X Y].
   rewrite (proj1 (lane_pc (S i) ltac:(lia) R Y)).
   destruct (Npc.ctl st i);[reflexivity|].
   rewrite <- (ContAdjacent.linear _ _ _ _ _ L I).
   change ((ContAdjacent.at_pc env s j (S i)=(cur st i+Npc.step st i) mod 2^32) <-> (ContAdjacent.at_pc env s j (S i)=(ContAdjacent.at_pc env s j i+Npc.step st i) mod 2^32)).
   rewrite (proj1 (lane_pc i ltac:(lia) R X)). reflexivity. }
 split;intros B R V;[apply (proj1 (A R V))|apply (proj2 (A R V))];exact (B R V).
Qed.
End Cycle.
End PipelineAdjacent.
