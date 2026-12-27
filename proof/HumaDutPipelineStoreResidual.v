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
Module PipelineStoreResidual.
Import StqFastTypeQPendingTools StqFastTypeQBPayload StqFastTypeQBPayloadAge
 StqFastTypeQBPayloadRoutes StqFastTypeQBPayloadFault StqFastTypeQBPayloadReady.
Lemma allocated start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqCommit.rob_store (fst(s j)) i=true ->
 exists a b,span env s j i a b.
Proof.
 intros L E N Fetch T S0. pose proof (DutEdge.previous _ _ _ _ L) as J.
 rename Fetch into U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N U) as (D&C0&_).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D N (proj1 (StqFastTypeQRProof.maintained _ _ _ _ J D N C0))) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D N Ready) as Q.
 pose proof (proj2 (proj2 E)) as V.
 destruct (StqFastTypeQOwned.selected _ _ _ _ _ i L E D (le_n _)) as (a&b&A&B).
 pose proof (StqFastTypeQOpClass.simple _ _ _ _ _ i L E D N (le_n _) S0) as Y.
 destruct (StqFastTypeQOwned.physical _ _ _ _ _ _ _ J B Y) as [D0 [W _]].
 destruct (StqFastTypeQRReady.prepare _ _ _ _ _ L E D N Ready Q i (le_n _) V a b B W) as (Z&_&X&_).
 pose proof (proj1 B) as C. pose proof (proj1 (proj2 (proj2 B))) as Active.
 destruct (StqFastTypeQBalance.aligned _ _ _ _ _ _ _ _ J C Active W Z X) as [Eq Tr].
 set (q:=StqFastTypeQIssue.index (fst (s a)) b) in *. fold q in D0. exists a,b. unfold span. rewrite D0.
 assert (Lim:0<=q<64) by (unfold q,StqFastTypeQIssue.index;apply Z.mod_pos_bound;lia).
  split;[exact B|]. split;[exact A|].
 split;[exact (conj Active (conj W eq_refl))|]. intros t Z0. split;[exact (proj1 (proj1 (proj2 C) t Z0))|].
 pose proof (StqFastTypeQWalk.advance _ _ _ _ _ _ _ J C Active W Tr) as G.
 assert (Live:forall x,(a<x<=j)%nat -> MemReadyStore.live (fst (s x)) q=true).
 { intros x Y0. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ x J ltac:(lia))) as [f F].
   exact (proj2 (StqFastTypeQRWindow.live _ _ _ F Lim) (proj2 (G x Y0))). }
 split;[apply Live;lia|]. intros Z1.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia))) as [f F].
 exact (StqFastTypeQFree.protected _ _ F (proj1 (G t ltac:(lia))) _ Lim (Live t ltac:(lia))).
Qed.

Theorem noticed start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 span env s j i a b ->
 exists k r v,(a<r<k)%nat /\ (k<j)%nat /\ response env s j i r=Some v /\
 pending (fst (s k)) (qid s j i)=true.
Proof.
 intros L E N F T B.
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 set (q:=qid s j i) in *. pose proof (proj1 (held _ _ _ _ _ _ _ O B)) as Q. change (0<=q<64) in Q.

 pose proof (StqFastTypeQBDDecoded.kind _ _ _ _ _ _ _ O N B) as Z.
 pose proof (eq_trans (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 B)))))) Z) as K0.
 destruct (StqFastTypeQBFNotify.past _ _ _ _ _ _ _ L E N F B K0 T) as (k&X&H&V).
 destruct B as [C [A [W G]]]. unfold qid in q. fold q in W,G.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a O ltac:(lia))) as [d M].
 assert (R:SqNextControl.fresh (fst (s a)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ M q Q)). exists b. split;[exact W|].
   intros t K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
 destruct (StqFastTypeQBSuccess.earlier _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k O ltac:(lia)) Q (proj1 X) R
   V (or_introl H)) as [r [v [I J]]].
 exists k,r,v. exact (conj I (conj (proj2 X) (conj J H))).
Qed.

Lemma status start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst(s j))=false ->
 span env s j i a b ->
 let st:=fst(s j) in let q:=qid s j i in
 StqFastTypeQBPayloadValid.available st q 21=true /\ physical st q=true.
Proof.
 intros L E N F T B st q. pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (noticed _ _ _ _ _ _ _ L E N F T B) as (k&r&v&R&X&H&_).
 destruct (history (response env s j i) a j ltac:(exists r,v;split;[lia|exact H])) as (m&w&W).
 pose proof (StqFastTypeQBSingleControl.stable _ _ _ _ _ _ _ O N B
   (StqFastTypeQBSingleClosed.history _ _ _ _ O N F i a b B)) as K.
 destruct (StqFastTypeQBDelivered.kept _ _ _ _ _ _ _ _ _ O B W K) as [P U].
 exact (conj (proj2 U (StqFastTypeQBSource.covered _ _ _ _ _ _ _ O B m w W)) P).
Qed.

Definition fields st i :=
 let q:=SqCursor.position st i in
 (q-SqCursor.head st) mod 64<MemReadyRing.count st /\
 StqTrace.ff st q 21 1=1 /\ StqTrace.ff st q 11 1=1 /\ StqTrace.ff st q 3 1=1 /\
 StqTrace.ff st q 15 7=ExLoadRetire.robno st i.
Definition remaining st i :=
 let q:=SqCursor.position st i in
 StqTrace.ff st q 13 1=0 /\ StqTrace.ff st q 1 1=0 /\ StqTrace.ff st q 5 1=0 /\
 StqTrace.ff st q 14 1=MemReady.rob_flag st i.
Lemma at_event init env s j i :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 let st:=fst(s j) in StqProtocol.committing st i=true ->
 StqTrace.qid st i=SqCursor.position st i -> fields st i.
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
 destruct (status _ _ _ _ _ _ _ L E N F T B) as [W P].
 pose proof (proj2 (proj2 (StqFastTypeQBPayloadSeen.reached _ _ _ _ _ _ _ J B))
   (StqFastTypeQBFReplay.present _ _ _ _ _ _ _ L E N F T B)) as Data.
 unfold fields. rewrite <-Eq.
 pose proof (proj1 (proj2 B)) as Aj.
 destruct (held _ _ _ _ _ _ _ J B) as [Q K].
 split.
 - apply (proj1 (StqFastTypeQRWindow.live _ _ _ H Q)).
   destruct j as [|j];[lia|]. exact (proj1 (proj2 (proj2 (proj2 (proj2 B)) j ltac:(lia)))).
 - split;[exact (proj1 (Z.eqb_eq _ _) W)|].
   split;[exact (proj1 (Z.eqb_eq _ _) P)|].
   split;[exact (proj1 (Z.eqb_eq _ _) Data)|].
   destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
   pose proof (SharedIssue.consistent _ _ _ _ i J (or_intror (FrontRetired.history _ _ _ _ J A))) as U.
   pose proof (proj1 (NpcDeepTagUnited.shared _ _ _ _ J N F)) as Dr.
   pose proof (StqFastTypeQOpClass.simple _ _ _ _ _ i L E Dr N (le_n _) S0) as Ty.
   rewrite (proj1 (SqNextReplay.event _ _ _ _ _ L E)) in Ty.
   pose proof (proj1 (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ _ L I E T U)) Ty) as Op.
   rewrite (GprOriginCommit.dispatched _ _ _ _ _ L I E U) in Op.
   assert (NZ:GprOrigin.source s j i<>0) by (intro G;rewrite G in Op;discriminate).
   pose proof (proj1 (K j ltac:(lia))) as Z. rewrite (raw _ _ _ H Q) in Z.
   pose proof (proj1 (proj2 (proj2 (proj2 (RobPhysical.event _ _ _ _ _ L E))) i (le_n _))) as Bound.
   refine (eq_trans Z _). symmetry. destruct j;[lia|].
   exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ J I)
     (GprOriginLink.retained _ _ _ _ _ J Bound NZ)).
Qed.
Section Slots.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Theorem lane i : (i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> fields st i.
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
Theorem reduce i:(i<8)%nat -> ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> (MemReadyPermit.ready s j i <-> remaining st i).
Proof.
 intros I R C A. rewrite <- (MemReadyPermit.readiness _ _ _ _ _ L R).
 destruct (lane i I R C A) as (U&W&P&D&T).
 split.
 - intros (_&_&_&_&F&B&G&_&Z). exact (conj F (conj B (conj G Z))).
 - intros (F&B&G&Z). exact (conj U (conj W (conj P (conj D (conj F (conj B (conj G (conj T Z)))))))).
Qed.
Definition store i:=ContGate.rst st=true -> StqProtocol.committing st i=true ->
 MemReadyPermit.accepted s j i -> remaining st i.
Theorem slots:
 (forall i,(i<8)%nat -> ContGate.rst st=true -> MemReadyDone.completed st i ->
 StqProtocol.committing st i=true -> MemReadyPermit.accepted s j i -> MemReadyPermit.ready s j i)
 <-> forall i,(i<8)%nat -> store i.
Proof.
 split.
 - intros B i I R C A. apply (proj1 (reduce i I R C A)).
   exact (B i I R (MemReadyDone.store _ _ _ _ _ L I R C) C A).
 - intros B i I R _ C A. exact (proj2 (reduce i I R C A) (B i I R C A)).
Qed.
End Slots.
End PipelineStoreResidual.
