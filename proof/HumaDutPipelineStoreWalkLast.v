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
From Huma Require Import HumaDutFrame HumaDutPipelineStoreWalkOrigin HumaDutPipelineDataBypassConsumed
 HumaDutPipelineDataIndices HumaDutWbRobGeneration HumaDutStqFastTypeQBPaidResident
 HumaDutRobDonePhysical HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute
 HumaDutNpcDeepStaTlbPins.
Module PipelineStoreWalkLast.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge.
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
Theorem origin:exists t m k u,
 WbRobGeneration.origin env s j (RobPhysical.index old i) t m /\
 (S t<k<j)%nat /\ (4<=u<7)%nat /\ PipelineDataBypassConsumed.valid (fst(s k)) u /\
 NpcDeepStaTlbLast.last s j (PtwDrob.robno old i) k (PipelineDataIndices.port u).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ J N) as NA.
 pose proof (FrontRetired.pending _ _ _ _ J NA) as H.
 destruct (PipelineStoreWalkOrigin.decoded _ _ _ _ L E N T K) as [X Ty]. fold i x in X.
 assert (D:StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by (rewrite X;exact K).
 destruct (lifetime _ _ _ _ _ L E NA H T D) as (a&b&B).
 destruct (StqFastTypeQBFResponse.status _ _ _ _ _ L E NA H T D) as [U Phys].
 pose proof (proj1 (proj1 (StqFastTypeQBPayloadSeen.reached _ _ _ _ _ _ _ J B)) U) as Present.
 destruct (StqFastTypeQBPayloadRoutes.history _ _ _ Present) as (m&p&M).
 destruct (StqFastTypeQBPayloadReady.latest_response _ _ _ _ _ _ _ _ _ J B M Phys) as (k&v&R&Val&Last).
 pose proof (MatchPath.earlier _ _ _ _ k J ltac:(lia)) as Lk.
 destruct (NpcDeepStaTlbSv32.returned _ _ _ _ (qid s j i) v Lk Val) as (n&O&G&C&_).
 assert (Y:NpcDeepStaTlbStore.selected env s j i k n) by exact (conj O (conj G (conj C Last))).
 assert (Unique:NpcDeepStaTlbOwner.unique s j i k n).
 { split.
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
 }
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ J (proj1 B)) as Gen.
 pose proof (proj1 M) as Age.
 destruct a as [|a];[pose proof (proj1 (proj2 B));lia|].
 exists a,b,k,(4+n)%nat. split;[exact Gen|]. split;[lia|]. split;[lia|].
 split;[destruct n as [|[|[|n]]];[exact C|exact C|exact C|lia]|].
 destruct Unique as [A [Skip Avoid]].
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ J I)) as Q.
 unfold old. split.
 - rewrite (NpcDeepStaTlbRoute.selected_at _ _ _ _ _ Lk Q).
   replace (PipelineDataIndices.port (4+n)%nat) with (ReadZero.id(PtwDport.result(NpcDeepStaTlbChannel.channel n))) by (destruct n as [|[|[|n]]];[reflexivity|reflexivity|reflexivity|lia]).
   refine (NpcDeepStaTlbOwner.dispatch _ _ _ O _ Skip).
   destruct (Frame.at_edge _ _ _ _ Lk) as [d Hk].
   unfold NpcDeepStaTlbRoute.fire. rewrite (NpcDeepStaTlbOwner.active _ _ _ Hk O C),A,Z.eqb_refl. reflexivity.
 - intros r W. rewrite (NpcDeepStaTlbRoute.selected_at _ _ _ _ _ (MatchPath.earlier _ _ _ _ r J ltac:(lia)) Q).
   rewrite <- (app_nil_r NpcDeepStaTlbPins.lanes), (NpcDeepStaTlbOwner.skip _ _ _ [] (Avoid r W)). reflexivity.
Qed.
End Trace.
End PipelineStoreWalkLast.
