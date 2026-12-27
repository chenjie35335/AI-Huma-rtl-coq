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
From Huma Require Import HumaDutPipelineStoreResidual HumaDutStqFastTypeQBSingleMiss
 HumaDutStqWrite HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQBChoice HumaDutStqFastTypeQBPort
 HumaDutStqStaTrMux HumaDutStqStaTrRows HumaDutNpcDeepStaTlbOnce
 HumaDutNpcDeepStaTlbOrigin.
Module PipelineStorePf.
Import StqWrite StqFastTypeQBTarget StqFastTypeQBChoice StqFastTypeQBPort StqFastTypeQBPayload StqFastTypeQBPayloadFault.
(* A retry reads an entry with no PA. A direct response must come from
   a current STA. Neither path can set PF after a successful translation
   in a generation that has already issued its single STA. *)
Lemma blocked init env s t q :
 DutTrace.legal init env s t -> 0<=q<64 ->
 physical (fst(s t)) q=true -> StqStaReplay.winner env s t q=None ->
 miss (fst(s t)) q=false.
Proof.
 intros L Q PA Idle. destruct (miss (fst(s t)) q) eqn:Miss;[exfalso|reflexivity].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (StqFastTypeQBSingleMiss.either _ _ H _ Q (or_introl Miss)) as V.
 assert (D:forall b,(b=t0 \/ b=t1 \/ b=t2) -> flag_of (fst (s t)) (hit (final b) (StqStaTrRows.gates q))=true ->
   False).
 { intros b B E. assert (P:final b=p0 \/ final b=p1 \/ final b=p2)
     by (destruct B as [-> | [-> | -> ]];[left|right;left|right;right];reflexivity).
   destruct (decode _ _ _ _ H Q P E) as [M R]. destruct (NpcDeepStaTlbOrigin.chosen_detail _ _ _ _ L b B M) as [[_ [X _]]|(l&I&S&Tag&_)].
   - rewrite R in X. exact (Bool.diff_true_false (eq_trans (eq_sym PA) X)).
   - rewrite R in Tag. exact (StqFastTypeQBSource.immediate _ _ _ _ _ _ L I S Tag Idle). }
 unfold StqStaTrMux.pick in V.
 destruct (flag_of _ (StqStaTrRows.h2 _)) eqn:T2;[exact (D t2 (or_intror (or_intror eq_refl)) T2)|].
 destruct (flag_of _ (StqStaTrRows.h1 _)) eqn:T1;[exact (D t1 (or_intror (or_introl eq_refl)) T1)|].
 destruct (flag_of _ (StqStaTrRows.h0 _)) eqn:T0;[exact (D t0 (or_introl eq_refl) T0)|contradiction].
Qed.
Local Opaque StqStaReplay.winner.
Lemma cleared init env s j q a b k :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBTrace.generation env s j q a b -> 0<=q<64 ->
 (a<k<j)%nat -> StqFastTypeQBFNotify.available (fst(s k)) q ->
 fault (fst(s j)) q=false.
Proof.
 intros L N G Q K [Pending Good].
 pose proof (NpcDeepStaTlbOnce.allocated _ _ _ _ _ _ _ L Q G) as A.
 destruct (StqFastTypeQBSuccess.earlier _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))
   Q (proj1 K) A Good (or_introl Pending)) as (r&v&R&Y).
 destruct (NpcDeepStaTlbDone.sent _ _ _ _ _ _ _ L Q G r v ltac:(lia) Y) as (u&p&U&E).
 assert (Stable:forall t,(k<=t<=j)%nat -> fault (fst(s t)) q=false).
 { intros t [T J]. revert J. induction T as [|t T IH];intro J;[exact Good|].
   pose proof (MatchPath.earlier _ _ _ _ (S t) L J) as P.
   pose proof (DutEdge.previous _ _ _ _ P) as D.
   assert (Gt:StqFastTypeQBTrace.generation env s t q a b).
   { destruct G as [B [W H]]. split;[lia|]. split;[exact W|intros;apply H;lia]. }
   pose proof (NpcDeepStaTlbDone.holds _ _ _ _ _ _ _ D
      ltac:(intros m n M;apply N;lia) Q Gt r v ltac:(lia) Y) as PA.
   pose proof (NpcDeepStaTlbOnce.once _ _ _ _ _ _ _ L N Q G u t p ltac:(lia) ltac:(lia) E) as Idle.
   rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ P Q)). unfold set.
   rewrite (blocked _ _ _ _ _ D Q PA Idle),(IH ltac:(lia)).
   rewrite (proj2 (proj2 (proj2 (proj2 G) t ltac:(lia))) ltac:(lia)). reflexivity. }
 exact (Stable j ltac:(lia)).
Qed.
Lemma at_event init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> StqTrace.ff st (SqCursor.position st i) 13 1=0.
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
 destruct (PipelineStoreResidual.allocated _ _ _ _ _ L E N F T S0) as (a&b&B).
 pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ J N B) as Z.
 pose proof (eq_trans (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 B)))))) Z) as K0.
 destruct (StqFastTypeQBFNotify.past _ _ _ _ _ _ _ L E N F B K0 T) as (k&K&V).
 pose proof (proj1 (StqFastTypeQBPayload.held _ _ _ _ _ _ _ J B)) as Q.
 pose proof (cleared _ _ _ _ _ _ _ _ J N (proj2 B) Q K V) as Good.
 rewrite <-Eq. unfold fault,StqFastTypeQBPayloadValid.available in Good.
 apply Z.eqb_neq in Good. fold st in Good.
 assert (R:0<=StqTrace.ff st (StqTrace.qid st i) 13 1<2) by (apply Z.mod_pos_bound;lia).
 lia.
Qed.
Section Slots.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem lane i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> StqTrace.ff st (SqCursor.position st i) 13 1=0.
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
End Slots.
End PipelineStorePf.
