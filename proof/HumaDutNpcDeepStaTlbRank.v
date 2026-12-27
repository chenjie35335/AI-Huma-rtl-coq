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
Module NpcDeepStaTlbRank.
Import StqFastTypeQBalance StqFastTypeQBPayloadAge.
Lemma progress init env s j i a b n: DutTrace.legal init env s j ->
 RobHistory.continuous env s a j n ->
 RobEnqueue.active (fst(s a)) b -> StqFastTypeQRank.req (fst(s a)) b=true ->
 inventory s j i a b -> let q:=StqFastTypeQIssue.index (fst(s a)) b in
 intact s j a q -> forall t,(a<=t<=j)%nat -> valid s j i t q.
Proof.
 intros L [T [F _]] A W I q J t [D U]. induction D as [|t D IH].
 - exact (baseline _ _ _ _ _ _ _ L T A W I).
 - destruct (F t ltac:(lia)) as [R [X _]].
   exact (advance _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L U) R U
      (IH ltac:(lia)) X (J t ltac:(lia))).
Qed.
Import StqFastTypeQFree.
Lemma injective st q p:0<=q<64 -> 0<=p<64 -> delta st q=delta st p -> q=p.
Proof.
 intros Q P E. apply (f_equal (fun r=>(SqCursor.head st+r) mod 64)) in E. unfold delta in E.
 rewrite !Z.add_mod_idemp_r in E by lia.
 replace (SqCursor.head st+(q-SqCursor.head st)) with q in E by lia.
 replace (SqCursor.head st+(p-SqCursor.head st)) with p in E by lia.
 now rewrite (Z.mod_small _ _ Q),(Z.mod_small _ _ P) in E.
Qed.
Theorem open_row init env s j i a b:
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBPayload.span env s j i a b ->
 forall t,(a<t<=j)%nat -> forall p,0<=p<64 ->
 StqFastTypeQAck.open_entry (fst(s t)) p -> StqFastTypeQIdentity.stored (fst(s t)) p=rob s j i ->
 p=qid s j i.
Proof.
 intros L E N B t T p P H M. pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N (FrontRetired.pending _ _ _ _ J N)) as (D&C0&_).
 destruct (StqFastTypeQRProof.maintained _ _ _ _ J D N C0) as [G Windows].
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D N G) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D N Ready) as Paid.
 pose proof (proj1 (StqFastTypeQBPayload.held _ _ _ _ _ _ _ J B)) as Q.
 destruct B as [B [_ [[A [W Addr]] _]]].
 destruct (StqFastTypeQRReady.prepare _ _ _ _ _ L E D N Ready Paid i (le_n _) (proj2 (proj2 E)) a b B W)
   as (Z&_&X&_).
 assert (V:valid s j i t (qid s j i)).
 { unfold qid. rewrite <-Addr. exact (progress _ _ _ _ _ _ _ _ J (proj1 B) A W Z X t ltac:(lia)). }
 assert (R:DutTrace.signal (env t) reset_n_id 1 1).
 { destruct (Nat.eq_dec t j) as [->|Y];[exact (proj1 (proj2 E))|].
   exact (proj1 (proj1 (proj2 (proj1 B)) t ltac:(lia))). }
 destruct (Windows t ltac:(lia) R p P H) as (x&U&_&K&F).
 pose proof (StqFastTypeQRInventory.backlog _ _ _ _ _ _ _ _ L E D N (le_n i) B Paid t T) as Z0.
 assert (Y:0<=x<128).
 { destruct t as [|t];[lia|]. pose proof (proj1 (RobCapacity.on_trace _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) J ltac:(lia)))) as Bound.
   unfold RobCapacity.valid in Bound. lia. }
 set (n:=RobPhysical.index (fst(s j)) i) in *. fold n in Z0.
 assert (Eq:n=StqFastTypeQRing.idx (fst(s t)) x).
 { unfold StqFastTypeQRing.idx. rewrite <-K,M. unfold rob. now rewrite Nat2Z.id. }
 cbv zeta in Z0. rewrite Eq,(StqFastTypeQRing.relative _ _ Y) in Z0.
 apply (injective (fst(s t)) _ _ P Q). rewrite F,<-Z0. exact (eq_sym (proj2 (proj2 V))).
Qed.
End NpcDeepStaTlbRank.
