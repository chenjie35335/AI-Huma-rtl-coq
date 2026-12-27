From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutStqStaMode.
Import NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutPtwNextDrob HumaDutStqStaMode.

From Huma Require Import HumaDutNpcDeepStaTlbOwner HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutNpcDeepStaTlbStore HumaDutGprOriginLink HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutRobDonePort HumaDutRobDoneCursor HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbTag HumaDutPipelineStoreReport HumaDutSlots HumaDutStqStaStage.
From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbPort HumaDutStqStaMode
 HumaDutWalkNext HumaDutPtwNextRefFault.
Import NpcDeepStaTlbSv32 NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore
 HumaDutNpcDeepStaTlbChannel HumaDutPtwNextDport HumaDutPtwNextDrobHistory
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutStqStaStage
 HumaDutPtwNextRefFault HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutSlots
 HumaDutMatchPath HumaDutEdge.
From Huma Require Import HumaDutNpcDeepStaTlbRefill HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbForward HumaDutExLoadMux HumaDutReadZero HumaDutLoadCore.
From Huma Require Import HumaDutNpc HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbClosed
 HumaDutNpcDeepStaTlbStable HumaDutPipelineStorePorts HumaDutPriority HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutNpcDeepStaTlbCollision HumaDutNpcDeepStaTlbLdSafe
 HumaDutStqFastTypeQBPayloadSeen HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBFResponse
 HumaDutStqFastTypeQBPayloadReady HumaDutNpcDeepStaTlbOperand HumaDutPipelineDataMatch
 HumaDutStqStaRequest HumaDutStqFastTypeNormal HumaDutStqFastTypeStore HumaDutSharedIssue
 HumaDutGprOriginCommit HumaDutMatchReplay HumaDutSqNextReplay HumaDutFrontRetired
 HumaDutLdEnable HumaDutNpcDeepStaTlbLane HumaDutPipelineClosure.
Module PipelineStoreWalkOrigin.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Lemma vpn init env s k n:DutTrace.legal init env s k -> (n<3)%nat ->
 PipelineDataMatch.va (fst(s k)) (4+n)%nat=bitSlice (StqStaRequest.request_at env s k (NpcDeepStaTlbLane.path_at n)) 12 32.
Proof.
 intros L N. destruct StqStaRequest.checked as (_&_&_&_&_&_&A&B&C).
 destruct n as [|[|[|n]]];cbn [NpcDeepStaTlbLane.path_at Nat.eqb];[rewrite <-(StqStaRequest.on_trace _ _ _ _ _ L A)|rewrite <-(StqStaRequest.on_trace _ _ _ _ _ L B)|rewrite <-(StqStaRequest.on_trace _ _ _ _ _ L C)|lia];reflexivity.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis P:PipelineSv32Store.permit old i=true.
Hypothesis F:StqStaMode.direct old=false.
Lemma decoded : MatchReplay.dispatched s j i=x /\ Npc.ty old i=6.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 pose proof (SharedIssue.consistent _ _ _ _ i J (or_intror (FrontRetired.history _ _ _ _ J N))) as U.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L B E U) as Y. fold x in Y.
 split;[exact Y|].
 pose proof (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ i L B E T U)) as Z.
 rewrite Y in Z. unfold old,i. rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)).
 exact (proj2 Z (StqFastTypeStore.store_opcode _ K)).
Qed.
Theorem origin:exists a b m p l k n,span env s j i a b /\ last (sta env s j i) a j m p /\
 NpcDeepStaTlbOperand.issued env s j i a b m l /\ (S m<=k<j)%nat /\ (n<3)%nat /\
 NpcDeepStaTlbMode.valid (fst(s k)) (NpcDeepStaTlbLane.path_at n) /\
 NpcDeepStaTlbRecord.origin s j i k n /\
 PipelineDataMatch.va (fst(s k)) (4+n)%nat=bitSlice (NpcDeepStaTlbOperand.total s m l) 12 32.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J N) as NA.
 pose proof (FrontRetired.pending _ _ _ _ J NA) as H.
 destruct decoded as [X Ty].
 assert (D:StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by (rewrite X;exact K).
 destruct (lifetime _ _ _ _ _ L E NA H T D) as (a&b&B).
 destruct (StqFastTypeQBFResponse.status _ _ _ _ _ L E NA H T D) as [U Phys].
 pose proof (proj1 (proj1 (StqFastTypeQBPayloadSeen.reached _ _ _ _ _ _ _ J B)) U) as Present.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ Present) as (m&p&M).
 destruct (StqFastTypeQBPayloadReady.latest_response _ _ _ _ _ _ _ _ _ J B M Phys) as (k&v&R&Val&Last).
 pose proof (MatchPath.earlier _ _ _ _ k J ltac:(lia)) as Lk.
 destruct (NpcDeepStaTlbSv32.returned _ _ _ _ (qid s j i) v Lk Val) as (n&O&G&C&_).
 assert (Y:NpcDeepStaTlbStore.selected env s j i k n) by exact (conj O (conj G (conj C Last))).
 destruct (NpcDeepStaTlbOperand.origin _ _ _ _ _ _ _ _ _ _ _ J NA B M R Y) as (l&Issued&VA).
 exists a,b,m,p,l,k,n. refine (conj B (conj M (conj Issued (conj R (conj O (conj C (conj _ _))))))).
 2:{ rewrite (vpn _ _ _ _ _ Lk O),VA. reflexivity. }
 refine (NpcDeepStaTlbOwner.assigned init env s j i k n J I ltac:(lia) O C P F _).
 split.
 - exact (NpcDeepStaTlbTag.index init env s j i a b k n J I K B ltac:(destruct M as [[A0 A1] _];lia) Y).
 - assert (Eq:PtwDrob.robno (fst(s j)) i=rob s j i).
   { assert (V:GprOrigin.source s j i<>0) by (intro NZ;unfold x in K;rewrite NZ in K;discriminate).
     destruct j as [|jj];[lia|].
     exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ J I)
       (GprOriginLink.retained _ _ _ _ _ J (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ J) I)) V)). }
   rewrite Eq. apply (NpcDeepStaTlbCollision.cleared _ _ _ _ _ _ _ _ _ _ _ J B M R Y).
   destruct (NpcDeepStaTlbClosed.protected_slot _ _ _ _ _ _ _ _ _ _ n L E NA B M R) as [W A].
   split;[exact W|]. intros t Z. split;[exact (A t Z)|].
   exact (NpcDeepStaTlbLdSafe.excluded _ _ _ _ _ _ _ t J NA Ty B ltac:(pose proof (proj1 M);lia)).
Qed.
End Trace.
End PipelineStoreWalkOrigin.
