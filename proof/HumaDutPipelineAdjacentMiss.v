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
From Huma Require Import HumaDutPipelineAdjacent HumaDutPipelineAdjacentControl
 HumaDutPipelineAdjacentPredict HumaDutNpcDeepRecord HumaDutNpcNextOrigin HumaDutNpcNextBru
 HumaDutRobDoneGrant HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineAdjacentResolution HumaDutPipelineAdjacentSpan
 HumaDutPipelineAdjacentCursor.
From Huma Require Import HumaDutPipelineAdjacentPacket HumaDutPipelineAdjacentRedirect
 HumaDutPipelineAdjacentRob HumaDutPipelineAdjacentOrigin HumaDutWbRobGeneration
 HumaDutRobDoneBase HumaDutRobDoneHistory HumaDutRobDoneOffers HumaDutRobDonePhysical HumaDutRobDoneSpan HumaDutRobDone
 HumaDutStqFastTypeQRing HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRRepair HumaDutStqFastTypeQBBirth
 HumaDutSharedIssue HumaDutWbRobEnqueue HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneRecovery HumaDutRobDonePacket HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBOrder
 HumaDutRobDoneExecute HumaDutMatchRobPath HumaDutNpcNextPort HumaDutNpcNextPacket.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Module PipelineAdjacentMiss.
Import MatchFtqRead PipelineAdjacentPredict PipelineAdjacentRedirect StqFastTypeQRing
 WbRobRetained StqFastTypeQRAge.
Lemma earlier env s j n t m p:WbRobGeneration.origin env s j n t m -> (S t<p<=j)%nat ->
 WbRobGeneration.origin env s p n t m.
Proof.
 intros [[A [B C]] D] P. split;[|exact D]. split;[lia|].
 split;intros v V;[apply B|apply C];lia.
Qed.
Lemma bounded init env s p n:DutTrace.legal init env s (S p) ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in RobRecover.repair st ->
 RobRecover.resident (fst(s(S p))) n -> age st n<=RobRecover.offset st.
Proof.
 intros L R st [A F] X.
 destruct (advance _ _ _ _ _ L R F X) as [[[M [Y _]] _] [D _]].
 pose proof (proj1 (place _ _ (proj1 (RobCapacity.on_trace _ _ _ _ L)) X)) as B.
 pose proof (RobOccupancy.on_trace _ _ _ _ true L R) as V.
 change (Done.count (fst(s(S p)))=RobOccupancy.update st) in V.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (proj1 (RobCapacity.step d st H Y)) in V. unfold RobCapacity.next_count in V.
 rewrite F,A,(RobRecover.kept d st H) in V. fold st in D.
 rewrite (RobRecover.suspended d st H A) in D. lia.
Qed.
Section Cycle.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let st:=fst(s j).
Variable i:nat.
Hypothesis I:(i<7)%nat.
Hypothesis R:rst st=true.
Hypothesis A:active st (S i)=true.
Hypothesis F:ftq st i=ftq st (S i) \/
 (forall a m b n,MatchRobPath.retired env s j i=Some(a,m) ->
 MatchRobPath.retired env s j (S i)=Some(b,n) ->
 forall v,(a<=v<b)%nat -> NpcDeepJalIbAgeLive.running env s v=true).
Lemma inversion_only k l:NpcDeepRecord.source s j st i (S k) l ->
 miss (fst(s(S k))) l=true ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 /\ inversion (fst(s(S k))) l.
Proof.
 intros O Miss.
 destruct (PipelineAdjacentRob.pair _ _ _ _ i L N ltac:(lia) R A) as (t&m&u&n&P&Q&Ord).
 pose proof (proj1 (proj1 P)) as T. pose proof (proj1 (proj1 Q)) as U.
 destruct (NpcNextOrigin.source _ _ _ _ _ O) as (J&W&Hit&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d0 H0].
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H0
   (proj1 (proj2 (WbRobGeneration.held _ _ _ _ _ _ P))) (proj2 P))) as Z.
 assert (K:(S t<S k)%nat).
 { destruct (Nat.lt_ge_cases (S t) (S k));[assumption|].
   specialize (W (S t) ltac:(lia)). unfold st in W. congruence. }
 destruct (proj1 (proj2 (proj1 P)) (S k) ltac:(lia)) as (Power&Flush&Resident).
 split;[exact Power|].
 pose proof (prefix _ _ _ _ (S(S k)) L ltac:(lia)) as E.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ E)) as [d H].
 unfold NpcNextPort.hit in Hit. apply andb_true_iff in Hit as [V G]. apply Z.eqb_eq in G.
 assert (C:RobExecute.candidate (fst(s(S k))) l=true) by (rewrite (PipelineAdjacentRedirect.valid _ _ l H);exact (proj2 (andb_true_iff _ _) (conj V Miss))).
 destruct (registered _ _ _ _ l E Power Flush C) as [M Tag].
 assert (J0:(S(S k)<j)%nat).
 { destruct (Nat.eq_dec (S(S k)) j) as [Eq|Eq];[|lia].
   destruct (PipelineExtend.extend _ _ _ _ (S i) L N ltac:(lia) R (proj2 (PipelineAdjacent.prior _ _ _ _ L i I A)))
     as (e&v&B&_&Evt&_&D).
   pose proof (proj1 (RobDone.event _ _ _ _ _ B Evt)) as B0.
   rewrite (proj1 (D j (le_n j))) in B0. rewrite Eq in M. congruence. }
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N i _ _ ltac:(lia) P) as [X (a&Y&D)].
 destruct (PipelineAdjacentOrigin.from_slot _ _ _ _ L N (S i) _ _ ltac:(lia) Q) as [X1 (b&Y1&D1)].
 assert (Awake:forall v,(a<=v<b)%nat -> NpcDeepJalIbAgeLive.running env s v=true).
 { destruct F as [Eq|Run];[exact (PipelineAdjacentSpan.awake _ _ _ _ L _ _ _ _ _ X X1 Eq D D1)|exact (Run _ _ _ _ D D1)]. }
 pose proof (PipelineAdjacentSpan.safe _ _ _ _ L a b (S u) n ltac:(lia) ltac:(lia) (proj1 (proj2 Q)) Y1 Awake) as Safe.
 assert (J1:(S u<S(S k))%nat).
 { pose proof (MatchRobPath.rename_bounds _ _ _ _ Y) as B.
   destruct (Nat.lt_trichotomy (S u) (S(S k))) as [W1|[W1|W1]];[exact W1| |].
   - destruct (Frame.at_edge _ _ _ _ E) as [d1 H1].
     destruct (proj1 (proj2 Q)) as [Lim En]. rewrite W1 in En.
     pose proof (proj2 (proj1 (RobOffers.eligible _ _ H1 _ Lim En))). congruence.
   - pose proof (proj2 (proj2 (Safe (S(S k)) ltac:(lia)))). congruence. }
 destruct (Frame.at_edge _ _ _ _ E) as [g B].
 destruct (proj1 (proj2 (proj1 Q)) (S(S k)) ltac:(lia)) as (Reset&Clear&Young).
 pose proof (StqFastTypeQRRepair.repair _ _ B M Clear) as Repair.
 pose proof (SharedIssue.redirects _ _ _ _ L (or_intror (FrontRetired.history _ _ _ _ L N))
    (S(S k)) J0 Reset Repair) as Window.
 destruct (StqFastTypeQBBirth.physical _ _ B Window) as [Live [Offset _]].
 pose proof (bounded _ _ _ _ _ (prefix _ _ _ _ (S(S(S k))) L ltac:(lia)) Reset Repair Young) as Max.
 assert (Order:StqFastTypeQBOrder.younger (S t) m (S u) n).
 { unfold StqFastTypeQBOrder.younger,PipelineAdjacentRob.relation in *. lia. }
 pose proof (StqFastTypeQBPaidResident.prior _ _ _ _ _ _ _ _ _ _ E
   (earlier _ _ _ _ _ _ (S(S k)) P ltac:(lia)) (earlier _ _ _ _ _ _ (S(S k)) Q ltac:(lia)) Order) as Min.
 pose proof (proj1 (proj2 (advance _ _ _ _ _ E Power Flush Resident))) as Move.
 pose proof (proj1 (proj2 (advance _ _ _ _ _ E Power Flush Live))) as Shift.
 apply (defeat _ _ _ H C). pose proof (eq_trans (f_equal Z.to_nat G) (Nat2Z.id _)) as Eq. change (PipelineAdjacentRedirect.index (fst(s(S k))) l=RobPhysical.index st i) in Eq. rewrite Eq,<-Tag.
 fold (StqFastTypeQBBirth.slot (fst(s(S(S k))))). unfold st in *. lia.
Qed.
End Cycle.
End PipelineAdjacentMiss.
