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
From Huma Require Import HumaDutLdEnable HumaDutSharedIssue HumaDutFrontRetired
 HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutSqNextReplay.
Module PipelineLoadReady.
Local Opaque branches ExLoadArray.base.
Lemma join_rows st cs ss hs :
 Forall2 (ExLoadFinal.checked st) cs ss -> Forall2 ExLoadObserver.linked ss hs ->
 Forall (fun z:branch=>ExLoadObserver.linked (snd(fst z)) (snd z)) (List.combine (List.combine cs ss) hs).
Proof.
 intro C. revert hs. induction C;intros hs M;inversion M;subst;constructor;auto.
Qed.
Lemma same_slot init env s k n b:DutTrace.legal init env s k ->
 let st:=fst(s k) in ExLoadLast.issued st n b -> MemReadySelector.slot st b=ExLoadAgIssue.slot st b.
Proof.
 intros L st [_ [p [V W]]].
 destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
 destruct (pick_branch x p b N W) as [z [B K]].
 destruct K as [_ [_ [U _]]]. cbn [fst snd] in U. rewrite W in U.
 pose proof (join_rows st _ _ _ (ExLoadFinal.on_trace _ _ _ _ L) ExLoadObserver.checks) as J.
 destruct (proj1 (Forall_forall _ _) J z B) as [(_ & A & I & T & _ & _ & D & _) [_ [_ [_ [_ [C _]]]]]].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ _ D ltac:(lia)
    (tap_bit _ _ H _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ I)
    (PhysicalPc.get _ _ H _ _ _ _ T)) as M.
 unfold MemReadySelector.slot,MemReadySeen.index,ExLoadAgIssue.slot. rewrite U,C.
 refine (eq_trans _ (eq_sym (proj1 (Forall_forall _ _) (mapped st) _ B))).
 exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D) (proj2 M)).
Qed.


Lemma unique s j n k b p c: ExLoadLast.final s j n k b -> ExLoadLast.final s j n p c ->
 k=p /\ b=c.
Proof.
 intros [K [[_ [r [R A]]] H]] [P [[_ [v [V B]]] G]].
 destruct (Nat.lt_trichotomy k p) as [T|[->|T]].
 - rewrite (proj2 (H p ltac:(lia))) in V. discriminate.
 - split;congruence.
 - rewrite (proj2 (G k ltac:(lia))) in R. discriminate.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Valid:LdEnable.valid old i=true.
Lemma decoded:LdEnable.trap old=false /\ x mod 128=3.
Proof.
 pose proof Valid as X. unfold LdEnable.valid in X.
 rewrite !andb_true_iff,negb_true_iff,!Z.eqb_eq in X. destruct X as [[_ B] T].
 split;[exact T|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I.
 pose proof (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N))) as A.
 pose proof (proj2 (StqFastTypeNormal.exact_codes _ _ _ _ _ L I E T A)) as C.
 rewrite (GprOriginCommit.dispatched _ _ _ _ _ L I E A) in C.
 apply C. exact (eq_trans (eq_sym (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E)))) B).
Qed.
Lemma source k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 (MemReadyPayload.source s j i <->
 MemReadySelector.available d q=true /\ LdOwnerRead.owner_flag d q=MemReady.rob_flag old i).
Proof.
 intros T d q.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(pose proof (proj1 T);lia)) as R.
 pose proof (DutEdge.previous _ _ _ _ R) as R0.
 pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b L E N (proj1 decoded) (proj2 decoded) T) as C.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Plain.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ R0 (proj1(proj2 T)))) as B.
 pose proof (PipelineLoadReturned.valid init env s k (ExLoadRetire.robno old i) b R ltac:(intros a m U;apply Plain;pose proof (proj1 T);lia)
   (proj1 (bitSlice_bounds 27 34 _)) (proj1(proj2 T)) C) as Y.
 pose proof (same_slot _ _ _ _ _ _ R0 (proj1(proj2 T))) as V.
 fold d q in B,C,Y,V.
 destruct (Frame.at_edge _ _ _ _ R0) as [g H].
 destruct (NpcDeepLdIqLsuFaultBit.latch _ B) as [G W].
 assert (Loc:located (Stq.pg (NpcDeepLdIqLsuFaultBit.target q)) (Stq.ix (NpcDeepLdIqLsuFaultBit.target q)) (LdOwnerRead.ff q 10) 1)
   by (unfold located;rewrite W;auto).
 pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ Loc)) as Bound.
 fold d in Bound. unfold NpcDeepLdIqLsuFault.failed,flag in C.
 assert (Z:MemReadyPayload.good d b=MemReadySelector.available d q).
 { unfold MemReadyPayload.good,MemReadyPayload.field. rewrite V.
   unfold LdOwnerRead.ff in Y,C,Bound. rewrite Y,(Z.mod_small _ _ Bound),C. now rewrite !andb_true_r. }
 assert (J:MemReadyPayload.field d b 13 1=LdOwnerRead.owner_flag d q).
 { unfold MemReadyPayload.field. rewrite V. reflexivity. }
 rewrite <-Z,<-J. split;[|intro M;exists k,b;exact (conj T M)].
 intros (p&c&U&M). destruct (unique _ _ _ _ _ _ _ T U) as [<- <-]. exact M.
Qed.
Definition ready:=
 forall k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 MemReadySelector.available d q=true /\ LdOwnerRead.owner_flag d q=MemReady.rob_flag old i.
Theorem selected:MemReadyPayload.source s j i <-> ready.
Proof.
 split.
 - intros S0 k b T. exact (proj1 (source k b T) S0).
 - intro M. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N (proj1 decoded) (proj2 decoded)) as (k&b&T).
   exact (proj2 (source k b T) (M k b T)).
Qed.
End Report.
End PipelineLoadReady.
