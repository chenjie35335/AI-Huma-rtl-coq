From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStqStaMode HumaDutStqProtocol HumaDutLoadHistory
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutStqStaStage
 HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbStable HumaDutNpcDeepStaTlbLane
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutIrqWinner HumaDutPipelineAddress
 HumaDutPipelineStoreStall HumaDutStqStaWitness HumaDutCsrEvent.
Import NpcDeepStaTlbLane.
From Huma Require Import HumaDutNpcDeepLdIqClash HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep
 HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdWindow HumaDutNpcDeepTagUnited HumaDutFrontRetired
 HumaDutRobDonePhysical HumaDutRobDoneAllocation HumaDutWbRobRetained HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQOrigin HumaDutStqFastTypeQLink HumaDutWbRobEnqueue HumaDutLdOwnerOrigin
 HumaDutNpc HumaDutLdOwnerRead HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBalance HumaDutStqFastTypeQFree HumaDutStqFastTypeQIssue
 HumaDutStqFastTypeQRank HumaDutStqFastTypeQOwned HumaDutStqFastTypeQRWindow HumaDutStqFastTypeQRInventory
 HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRProof HumaDutStqFastTypeQRAll HumaDutStqFastTypeQAck
 HumaDutStqFastTypeQIdentity HumaDutStqFastTypeQRing HumaDutSqCursor HumaDutRobDoneCapacity HumaDutRobDoneHistory
 HumaDutRobDoneEnqueue HumaDutStqFastTypeQBTrace HumaDutStqTrace.
From Huma Require Import HumaDutNpcDeepStaTlbDone HumaDutNpcDeepStaTlbRank
 HumaDutStqFastTypeQBPayloadFault HumaDutMemReadyStore.
From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
From Huma Require Import HumaDutStqFastTypeQBFNotify HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBSuccess HumaDutStqFastTypeQBSingleClosed HumaDutStqFastTypeQBSingleControl HumaDutStqFastTypeQBSource HumaDutStqFastTypeQBDelivered HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutMemReadyPermit HumaDutMemReadyRing HumaDutMemReadyDone
 HumaDutMemReadyFinal HumaDutMemReady HumaDutContNextGate HumaDutContNextHistory HumaDutStqCommit
 HumaDutModeEvent HumaDutEdgeRetire HumaDutExistence HumaDutContinuation HumaDutEnvironment
 HumaDutStqFastTypeQBFReplay HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQWalk
 HumaDutStqFastTypeQOpClass HumaDutStqFastTypeNormal HumaDutStqFastTypeQPlain HumaDutStq
 HumaDutGprOriginCommit HumaDutGprOriginLink HumaDutSharedIssue HumaDutSqNextReplay
 HumaDutSqNextControl HumaDutExLoadRetire HumaDutMatchReplay HumaDutStqDataHit HumaStore.
From Huma Require Import HumaDutPipelineExtend HumaDutStqUpdate.
From Huma Require Import HumaDutPipelineStoreResidual HumaDutPipelineStoreGeneration
 HumaDutPipelineStoreCommitWindow HumaDutSqNextWb HumaDutStqFastTypeQCredit
 HumaDutStqFastTypeQBalance HumaDutRobDoneHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineStoreGeneration HumaDutPipelineStorePf.
Module PipelineStoreCommit.
Import StqFastTypeQBPayload StqFastTypeQBalance PipelineStoreResidual.
Definition waiting (s:nat->IFF) a j q:=
 0<=q<64 /\ (0<a<j)%nat /\ SqNextControl.fresh (fst(s a)) q=true /\
 forall t,(a<t<=j)%nat -> SqNextWb.committed (fst(s t)) q=false /\
   ((t<j)%nat -> SqNextControl.commit (fst(s t)) q=false).
Lemma interval init env s j i a b :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 span env s j i a b -> waiting s a j (StqTrace.qid (fst(s j)) i).
Proof.
 intros L A E B. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J A) as N.
 pose proof (FrontRetired.pending _ _ _ _ J N) as U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N U) as (D&C0&_).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D N (proj1 (StqFastTypeQRProof.maintained _ _ _ _ J D N C0))) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D N Ready) as Paid.
 pose proof (proj1 (StqFastTypeQBPayload.held _ _ _ _ _ _ _ J B)) as Lim.
 destruct B as [B [Aj [W G]]]. destruct W as [Active [W Eq]].
 destruct (StqFastTypeQRReady.prepare _ _ _ _ _ L E D N Ready Paid i (le_n _) (proj2 (proj2 E)) a b B W) as (Z&_&X&_).
 pose proof (proj1 B) as [T [F _]].
 set (q:=StqFastTypeQIssue.index (fst (s a)) b) in *. rewrite <- Eq in Lim |- *.
 assert (Y:forall t,(a<=t<=j)%nat -> valid s j i t q).
 { intros t [P V]. induction P as [|t P IH].
   - exact (baseline _ _ _ _ _ _ _ J T Active W Z).
   - destruct (F t ltac:(lia)) as [R [K _]].
     exact (advance _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) J V) R V
        (IH ltac:(lia)) K (X t ltac:(lia))). }
 assert (Fresh:SqNextControl.fresh (fst(s a)) q=true).
 { destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a J ltac:(lia))) as [d H].
   apply (proj2 (StqFastTypeQExact.every _ _ H q Lim)).
   assert (Wr:StqFastTypeQExact.writer (fst(s a)) q b) by exact (conj Active (conj W eq_refl)).
   exists b. split;[exact Wr|]. intros k K. exact (StqFastTypeQExact.unique _ _ _ _ Wr K). }
 assert (No:forall t,(a<=t<j)%nat -> SqNextControl.commit (fst(s t)) q=false).
 { intros t P. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia))) as [d H].
   apply (PipelineStoreCommitWindow.excluded _ _ H _ Lim).
   destruct (Y t ltac:(lia)) as [_ [_ V]].
   pose proof (decrease s j i t). pose proof (StqFastTypeQBalance.remaining s j i (S t) ltac:(lia)). lia. }
 split;[exact Lim|]. split;[exact Aj|]. split;[exact Fresh|].
 intros t. induction t as [|t IH];intros P;[lia|].
 split;[|intros V;exact (No (S t) ltac:(lia))].
 rewrite (proj2 (SqNextWb.on_trace _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) J ltac:(lia)) Lim)).
 destruct (Nat.eq_dec t a) as [->|D0].
 - unfold SqNextWb.live. rewrite Fresh,andb_false_r. reflexivity.
 - rewrite (proj1 (IH ltac:(lia))),(No t ltac:(lia)),andb_false_r. reflexivity.
Qed.
Lemma history init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> exists a, waiting s a j (SqCursor.position st i).
Proof.
 intros L A E st C Eq.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J A) as N.
 pose proof (FrontRetired.pending _ _ _ _ J N) as F.
 destruct (Frame.at_edge _ _ _ _ J) as [d H].
 apply andb_true_iff in C as [S0 Fl].
 assert (T:LdEnable.trap st=false).
 { destruct (LdEnable.trap st) eqn:R;[|reflexivity].
   unfold Stq.flush in Fl. rewrite (ModeEvent.flush d st H R) in Fl. discriminate. }
 destruct (allocated _ _ _ _ _ L E N F T S0) as (a&b&B).
 rewrite <-Eq. exists a. exact (interval _ _ _ _ _ _ _ L A E B).
Qed.
Lemma at_event init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> StqTrace.ff st (SqCursor.position st i) 1 1=0.
Proof.
 intros L A E st C Eq. destruct (history _ _ _ _ _ L A E C Eq) as (a&_&T&_&Y).
 pose proof (proj1 (Y j ltac:(lia))) as V. fold st in V. unfold SqNextWb.committed in V.
 apply Z.eqb_neq in V.
 assert (0<=StqTrace.ff st (SqCursor.position st i) 1 1<2) by (unfold StqTrace.ff;apply Z.mod_pos_bound;lia). lia.
Qed.
Section Slots.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem lane i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> StqTrace.ff st (SqCursor.position st i) 1 1=0.
Proof.
 intros I R C A. pose proof (proj1 (andb_prop _ _ C)) as Store.
 assert (V:EdgeRetire.rob_valid st i=1).
 { unfold StqCommit.rob_store,HumaStore.is_store in Store.
   exact (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ Store))). }
 pose proof (proj1 (proj1 A i (le_n _) Store)) as Eq.
 destruct (PipelineExtend.extend _ _ _ _ i L N I R V) as (env'&s'&K&B&E&_&H).
 pose proof (proj1 (H j (le_n _))) as X.
 pose proof (at_event _ _ _ _ _ K B E) as T. rewrite X in T. exact (T C Eq).
Qed.
Definition remaining i:=let q:=SqCursor.position st i in
 StqTrace.ff st q 5 1=0.
Definition store i:=ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> remaining i.
Theorem reduce i:(i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> (MemReadyPermit.ready s j i <-> remaining i).
Proof.
 intros I R C A. rewrite (PipelineStoreGeneration.reduce _ _ _ _ L N i I R C A).
 unfold PipelineStoreGeneration.remaining,remaining. cbv zeta. fold st.
 pose proof (PipelineStorePf.lane _ _ _ _ L N i I R C A) as P. fold st in P. rewrite (lane i I R C A),P. tauto.
Qed.
End Slots.
End PipelineStoreCommit.
