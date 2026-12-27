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
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultGate.
From Huma Require Import HumaDutCsrPathField HumaDutLoadHistory HumaDutFenceNextDenied HumaDutFenceNextDecode HumaDutFenceNextFetch.
From Huma Require Import HumaDutFaultLegal HumaDutFenceFaultArithmetic HumaDutFenceFaultSystem
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutFenceFaultEcall HumaDutPipelineFenceDecode
 HumaDutFaultVector HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch HumaDutSequential
 HumaDutCsrIrq HumaDutFence HumaDutModeNextLegal.
From Huma Require Import HumaDutSeqDecode HumaDutPipelineWfiGate.
From Huma Require Import HumaDutPtwNextHit HumaDutPtwNextRefFault HumaDutModeNextCause HumaDutPipelineEcallCauseValid.
From Huma Require Import HumaDutPipelineEcallCauseGates HumaDutPipelineFetchReport
 HumaDutPipelineTrapFence HumaDutPipelineZicsrPermit HumaDutModeTrace HumaDutTrapLogic
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutStqFastTypeQNoA.
Module PipelineEcallCause.
Import PipelineEcallCauseGates.
Lemma other st m:call st=false -> (m=0 \/ m=1 \/ m=3) ->
 (flag st 214139=(call st && (word st 232776=?3)) /\
  flag st 214080=(call st && (word st 232776=?1)) /\
  flag st 214000=(call st && (word st 232776=?0))) ->
 ModeNextCause.exception st<>8+m.
Proof.
 intros C M [X [Y Z]]. unfold ModeNextCause.exception. rewrite X,Y,Z,C. cbn [andb].
 destruct (flag st 224209);[lia|]. destruct (flag st 224154);[lia|].
 destruct (flag st 224101);[lia|]. destruct (flag st 224069);[lia|].
 destruct (flag st 215646);[lia|]. destruct (flag st 213889);[lia|].
 destruct (flag st 213830);[lia|]. destruct (flag st 213766);[lia|].
 destruct (flag st 213686);lia.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis IRQ:word st 208728=0.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma selected:call st=true <-> PipelineFetchReport.accepts old i=true /\ x=115.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineFetchReport.selected _ _ _ _ L) as P. fold st old i in P.
 unfold call. rewrite andb_true_iff,Z.eqb_eq,<- P.
 split.
 - intros [D X]. split;[exact (PipelineTrapFence.fetch _ _ H D)|].
   exact (eq_trans (eq_sym (PipelineZicsrPermit.instruction _ _ _ _ L E N D)) (eq_sym X)).
 - intros [F X]. pose proof (proj1 (FaultFetch.clear _ _ H A IRQ F)) as D.
   split;[exact D|]. exact (eq_trans (eq_sym X) (eq_sym (PipelineZicsrPermit.instruction _ _ _ _ L E N D))).
Qed.
Theorem exact m:(m=0 \/ m=1 \/ m=3) ->
 (ModeNextCause.exception st=8+m <-> PipelineFetchReport.accepts old i=true /\ x=115 /\ word old 235493=m).
Proof.
 intro M. rewrite <-and_assoc,<-selected.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (ports d st H A) as G.
 destruct (call st) eqn:C.
 2:{ split;[intro X;exfalso;exact (other st m C M (ports d st H A) X)|intros [X _];discriminate]. }
 pose proof (proj1 (proj1 selected C)) as F.
 pose proof (PipelineFetchReport.selected _ _ _ _ L) as P. fold st old i in P.
 rewrite <-P in F.
 destruct (FaultFetch.clear _ _ H A IRQ F) as [D [Pg Acc]].
 pose proof (proj2 (proj1 selected C)) as X.
 assert (K:word st 209152=115) by exact (eq_trans (PipelineZicsrPermit.instruction _ _ _ _ L E N D) X).
 destruct (PipelineEcallCauseValid.system _ _ H K) as [Br [Ill Al]].
 destruct G as [Y [Z U]].
 pose proof (proj1 (ModeTrace.captured _ _ _ _ L)) as B.
 change (word st 232776=word old 235493) in B.
 pose proof (proj1 (get d st H 232776 2 846 810 ltac:(vm_compute;auto))) as R.
 change (0<=word st 232776<4) in R.
 rewrite <-B. unfold ModeNextCause.exception. rewrite Y,Z,U.
 unfold flag. rewrite Br,Pg,Acc,Ill,Al.
 assert (W:word st 232776=0 \/ word st 232776=1 \/ word st 232776=2 \/ word st 232776=3) by lia.
 destruct W as [->|[->|[->| ->]]];cbn [andb];try (change (11=8+m <-> true=true /\ 3=m);intuition lia);
 try (change (9=8+m <-> true=true /\ 1=m);intuition lia);
 try (change (8=8+m <-> true=true /\ 0=m);intuition lia).
 change ((if word st 213889=?1 then 6 else if word st 213830=?1 then 4 else
 if word st 213766=?1 then 15 else if word st 213686=?1 then 13 else 0)=8+m <-> true=true /\ 2=m).
 destruct (word st 213889=?1);[lia|]. destruct (word st 213830=?1);[lia|].
 destruct (word st 213766=?1);[lia|]. destruct (word st 213686=?1);lia.
Qed.
Theorem user:ModeNextCause.exception st=8 <-> PipelineFetchReport.accepts old i=true /\ x=115 /\ word old 235493=0.
Proof. exact (exact 0 ltac:(lia)). Qed.
Theorem supervisor:ModeNextCause.exception st=9 <-> PipelineFetchReport.accepts old i=true /\ x=115 /\ word old 235493=1.
Proof. exact (exact 1 ltac:(lia)). Qed.
Theorem machine:ModeNextCause.exception st=11 <-> PipelineFetchReport.accepts old i=true /\ x=115 /\ word old 235493=3.
Proof. exact (exact 3 ltac:(lia)). Qed.
End Run.
End PipelineEcallCause.
