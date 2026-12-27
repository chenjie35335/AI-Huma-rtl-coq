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
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutExLoadQueue.
From Huma Require Import HumaDutNpcDeepLdMask.


From Huma Require Import HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadAgIssue HumaDutExLoadResolve
 HumaDutExLoadLast HumaDutExLoadObserver HumaDutNpcDeepLdIqLsuClean HumaDutLdOwnerRead.
Import ExLoadOrigin ExLoadResolve ExLoadAgIssue.

From Huma Require Import HumaDutExLoadPackets HumaDutExLoadPaths HumaDutExLoadMux HumaDutExLoadFinal
 HumaDutExLoadResponse HumaDutExLoadArray HumaDutReadZero HumaDutBus HumaDutLoadCore
 HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdIqLsuFaultBit HumaDutPc
 HumaDutCsrPathIqLoadTag HumaDutStateNextProducer HumaDutExLoadReplay HumaDutGuard HumaDutStq.
Import ExLoadMux Bus LoadLogic ReadZero.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineLoadPfFinal
 HumaDutMemReadyPayload HumaDutMemReadySelector HumaDutMemReadySeen HumaDutMemReady
 HumaDutExLoadTree HumaDutExLoadRetire HumaDutExLoadPort HumaDutExLoadWidth
 HumaDutWbRobRetained HumaDutSlots HumaDutPriority HumaDutEdge
 HumaDutStqFastTypeQNoA HumaDutGprOrigin HumaDutGprOriginMatch HumaDutLoadHistory HumaDutIrqWinner.
From Huma Require Import HumaDutWbRobEdge HumaDutPipelineLoadReady HumaDutMemReadyFinal HumaDutMemReadyDone
 HumaDutMemReadyPermit HumaDutStqProtocol HumaDutLdEnable HumaDutContNextGate HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineExtend.
From Huma Require Import HumaDutPipelineLoadGeneration HumaDutPipelineRobGeneration
 HumaDutPipelineLoadDeviceSeen HumaDutPipelineLoadTake HumaDutPipelineLoadPresent
 HumaDutPipelineLoadResidual HumaDutPipelineLoadAgReady HumaDutPipelineLoadChannel
 HumaDutNpcDeepLdKeep HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineLoadSeen HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuWbp HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutPipelineLoadSample
 HumaDutPipelineLoadRawBypass HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadErase HumaDutPipelineLoadGroup.
Module PipelineLoadEntry.
Import NpcDeepLdKeep NpcDeepLdMask PipelineLoadWordMux.
Definition buffered st q:=state st q=6 \/ state st q=9 \/ state st q=10.
Lemma idle d st q:observed d st -> 0<=q<64 -> ~buffered st q ->
 PipelineLoadWordMux.device st q=false -> writing st q=false.
Proof.
 intros H Q B D. rewrite (NpcDeepLdWrite.actual d st H q Q).
 destruct (existsb _ _) eqn:Y;[|reflexivity]. exfalso.
 apply existsb_exists in Y as (c&I&M). unfold matched in M.
 rewrite andb_true_iff,Z.eqb_eq in M. destruct M as [F X]. subst q.
 destruct (flag st (id (ExLoadQueue.live_in (data c)))) eqn:E.
 - eapply (NpcDeepLdIqLsuWbp.masked _ _ _ (data c) H Q (fun X=>B (or_intror (or_introl X))) ltac:(change (In (data c) (map data ports));now apply in_map) E).
   + unfold ExLoadQueue.address. now rewrite E.
 - pose proof (PipelineLoadDeviceSeen.route _ _ H _ I F E) as A.
   unfold PipelineLoadDeviceSeen.queued in A. rewrite D,orb_false_r,Z.eqb_eq in A.
   apply B. now left.
Qed.
Definition window (s:nat->IFF) q t k:=
 (0<t<k)%nat /\ ~buffered (fst(s t)) q /\
 (forall u,(t<u<=k)%nat -> buffered (fst(s u)) q) /\
 (forall u,(t<u<=k)%nat -> flag (fst(s u)) (id (PipelineLoadPresent.capture q))=false).
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Local Notation avail k q := (MemReadySelector.available (fst(s k)) q).
Lemma first k q:DutTrace.legal init env s k -> (0<k)%nat -> 0<=q<64 ->
 (forall u,(u<k)%nat -> buffered (fst(s(S u))) q -> PipelineLoadSample.erased (fst(s u)) q=false) ->
 buffered (fst(s k)) q -> avail k q=false ->
 exists t,window s q t k /\ avail t q=false.
Proof.
 induction k as [|p IH];[lia|]. intros L _ Q E G A.
 assert (P:(0<p)%nat).
 { refine (proj1 (NpcDeepLdWindow.powered _ _ _ _ q L Q _)).
   unfold NpcDeepLdWindow.present,NpcDeepLdState.busy. rewrite negb_true_iff,Z.eqb_neq.
   change (state (fst(s(S p))) q<>0). unfold buffered in G. lia. }
 assert (U:avail p q=false).
 { destruct (PipelineLoadPresent.step _ _ _ _ _ L Q A) as [Y|Y];[rewrite (E p ltac:(lia) G) in Y;discriminate|exact Y]. }
 pose proof (proj1 (proj1 (orb_false_iff _ _) A)) as T.
 assert (Dec:{buffered (fst(s p)) q}+{~buffered (fst(s p)) q}).
 { unfold buffered. destruct (Z.eq_dec (state (fst(s p)) q) 6), (Z.eq_dec (state (fst(s p)) q) 9), (Z.eq_dec (state (fst(s p)) q) 10); intuition tauto. }
 destruct Dec as [B|B].
 2:{ exists p. split;[|exact U]. unfold window. split;[lia|]. split;[exact B|].
     split;intros u Z;replace u with (S p) by lia;assumption. }
 all: destruct (IH (DutEdge.previous _ _ _ _ L) P Q (fun u W=>E u ltac:(lia)) B U)
   as (t&[J [F [R V]]]&D);exists t;split;[|exact D];unfold window;split;[lia|];split;[exact F|];
   split;intros u Z;destruct (Nat.eq_dec u (S p));[subst;exact G|apply R;lia|subst;exact T|apply V;lia].
Qed.
Lemma held k q t:DutTrace.legal init env s k -> 0<=q<64 ->
 (forall u,(u<k)%nat -> buffered (fst(s(S u))) q -> PipelineLoadSample.erased (fst(s u)) q=false) ->
 window s q t k -> avail k q=avail t q.
Proof.
 intros L Q E [[T U] [B [G A]]].
 assert (Y:forall u,(t<=u<=k)%nat -> avail u q=avail t q).
 { induction u as [|p IH];intros Z;[lia|].
   destruct (Nat.eq_dec (S p) t) as [->|N];[reflexivity|].
   change ((flag (fst(s(S p))) (id (PipelineLoadPresent.capture q)) ||
     flag (fst(s(S p))) (id (PipelineLoadPresent.saved q)))=avail t q).
   rewrite (A (S p) ltac:(lia)), (PipelineLoadPresent.clock _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) Q (E p ltac:(lia) (G (S p) ltac:(lia)))).
   exact (IH ltac:(lia)). }
 apply Y. lia.
Qed.
End Trace.
Definition source st q:=NpcDeepLdFlush.waking st q=true \/ PipelineLoadGroup.wbd st q.
Definition ready (s:nat->IFF) j i:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno (fst(s j)) i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (state (fst(s k)) q=6 \/ state (fst(s k)) q=9) ->
 forall t,window s q t k -> source (fst(s t)) q ->
 MemReadySelector.available (fst(s t)) q=true.
Theorem reduce init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j ->
 (PipelineLoadSeen.pending s j i <-> ready s j i).
Proof.
 intros L N.
 assert (E:forall q,0<=q<64 -> forall u,(u<j)%nat -> buffered (fst(s(S u))) q ->
   PipelineLoadSample.erased (fst(s u)) q=false).
 { intros q Q u U G. exact (PipelineLoadErase.step _ _ _ _ _
     (WbRobRetained.prefix _ _ _ _ (S u) L ltac:(lia)) ltac:(intros a m X;apply N;lia) Q G). }
 split.
 - intros A k b F q G t W _. pose proof (proj1 F) as J.
   pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ K (proj1 (proj2 F)))) as Q.
   rewrite <- (held _ _ _ _ q t K Q (fun u U=>E q Q u ltac:(lia)) W). exact (A k b F G).
 - intros A k b F st q G. pose proof (proj1 F) as J.
   pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ K (proj1 (proj2 F)))) as Q.
   assert (P:(0<k)%nat).
   { destruct k;[|lia]. pose proof (proj1 (proj1 (proj2 F))) as X.
     rewrite (ExLoadLast.reset_zero _ _ _ K) in X. discriminate. }
   destruct (MemReadySelector.available st q) eqn:Y;[reflexivity|].
   destruct (first _ _ _ _ q K P Q (fun u U=>E q Q u ltac:(lia))
     ltac:(unfold buffered;fold st q;tauto) Y) as (t&W&D).
   exfalso. apply (Bool.diff_true_false). refine (eq_trans (eq_sym (A k b F G t W _)) D).
   destruct W as [T [B [Z _]]].
   pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as M.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d H].
   destruct (PipelineLoadTake.inactive _ _ _ H Q (PipelineLoadPresent.taking _ _ _ H Q D)) as [V [C _]].
   unfold source. destruct (NpcDeepLdFlush.waking (fst(s t)) q) eqn:X;[now left|right].
   exact (PipelineLoadGroup.entry _ _ _ _ q M Q (Z (S t) ltac:(lia))
     (idle _ _ _ H Q B V) V C X B).
Qed.
End PipelineLoadEntry.
