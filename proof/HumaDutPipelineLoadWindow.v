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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelineLoadPaCertain
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdIqLsuFault.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadReturned HumaDutPipelineLoadPf HumaDutPipelineDelivery
 HumaDutPipelineStoreWindow HumaDutStqStaMode HumaDutNpcDeepStaTlbStable.
From Huma Require Import HumaDutPipelineLoadWrite HumaDutCsrEvent.
From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbOwner
 HumaDutNpcDeepLoadTlbPriority HumaDutNpcDeepLoadTlbRecord HumaDutPipelineDelivery
 HumaDutPipelineLoadPaMatch HumaDutPipelineLoadPaWire HumaDutPipelineLoadPaMode
 HumaDutExLoadAgIssue HumaDutPipelineLoadPaAccept HumaDutPipelineLoadEffective HumaDutLdOwnerRead.
Module PipelineLoadWindow.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Lemma same_mode k b:
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall h a p,ExLoadAgHistory.paired s k q (S h) a -> PipelineLoadPaHistory.last s q a k p ->
 StqStaMode.direct (fst(s p))=StqStaMode.direct old.
Proof.
 intros Fin q h0 a0 p Pa0 Z.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro NZ0;unfold x in O;rewrite NZ0 in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 pose proof (PipelineDelivery.resident _ _ _ _ _ _ _ L E N A) as R.
 destruct Pa0 as [Y0 [U0 _]]. destruct Pa as [Y1 _]. unfold q in Y0. rewrite Y1 in Y0.
 inversion Y0;subst h0. destruct Z as [P0 _].
 exact (NpcDeepStaTlbStable.stable _ _ _ _ _ p _ P R ltac:(lia)).
Qed.
Definition inputs :=
 exists k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 (snd (AddMove.version old j i x)<>0 ->
 PipelineStoreBoth.pending env s h (snd (AddMove.version old j i x)) (Nat.pred a))) /\
 (StqStaMode.direct old=false -> forall h a p,ExLoadAgHistory.paired s k q (S h) a -> PipelineLoadPaHistory.last s q a k p ->
 PipelineLoadPaRoute.mapped (fst(s p)) old i q (PipelineLoadEffective.address env s j)).
Lemma discharge : inputs -> PipelineLoadReturned.prerequisites env s j.
Proof.
 intros (k&b&Fin&Rs&Map). exists k,b. split;[exact Fin|]. split.
 - exact (PipelineLoadPf.clean _ _ _ _ k b L E N F I K Fin).
 - split;[exact Rs|]. intros h a p Pa Z.
   pose proof (same_mode _ _ Fin h a p Pa Z) as Eq.
   destruct (StqStaMode.direct old) eqn:B;[|exact (Map eq_refl h a p Pa Z)].
   intros l _ _. rewrite Eq. split;[intro;exact B|discriminate].
Qed.
Definition requested k b :=
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 (snd (AddMove.version old j i x)<>0 ->
 PipelineStoreBoth.pending env s h (snd (AddMove.version old j i x)) (Nat.pred a)).
Lemma request k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 (PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0) -> requested k b.
Proof.
 intros T C. unfold requested. cbv zeta.
 intros h m a l Pa A D V. destruct C as [U|Z].
 - destruct Pa as (_&_&J&_). destruct T as [Y _].
   exact (PipelineStoreWindow.both _ _ _ _ L h (snd (AddMove.version old j i x)) (Nat.pred a) N0 U ltac:(lia)).
 - unfold AddMove.version in V. fold old i x in V. rewrite Z,Z.eqb_refl in V. contradiction.
Qed.
Theorem direct k b : ExLoadLast.final s j (ExLoadRetire.robno old i) k b -> StqStaMode.direct old=true ->
 (PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0) -> inputs.
Proof.
 intros T M C. exists k,b. split;[exact T|]. split;[|fold old;congruence].
 exact (request k b T C).
Qed.
Lemma mapped_pending k b :
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b -> requested k b ->
 PipelineLoadReport.safe env s j -> inputs.
Proof.
 intros Fin Rs S0. unfold requested in Rs. cbv zeta in Rs.
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 exists k,b. split;[exact Fin|]. split;[exact Rs|].
 intros D h0 a0 p Pa0 Last.
 pose proof (same_mode k b Fin h0 a0 p Pa0 Last) as Mode.
 pose proof (PipelineLoadOperand.sample _ _ _ _ L E N0 F I K k b Fin Rs) as R.
 destruct (PipelineLoadAgRoute.source _ _ _ _ L E N F I K S0 k b Fin R) as (Tag&h&m&a&Pa&A&_&VA).
 fold q in Pa0,Pa,VA,Last. fold i old n in Tag,A.
 assert (a=a0).
 { destruct Pa as (_&_&T&X&B). destruct Pa0 as (_&_&T0&X0&B0).
   destruct (Nat.lt_trichotomy a a0) as [Z|[Z|Z]];[rewrite (B a0 ltac:(lia)) in X0|exact Z|rewrite (B0 a ltac:(lia)) in X];discriminate. }
 subst a0.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 Fin) as T.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as Pk.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Pk (proj1(proj2 Fin))) as [Q X].
 fold q in Q,X. rewrite Tag in X.
 pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as C.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot. fold i in Slot.
 assert (Range:(0<p<j)%nat) by (destruct Pa as (_&Time&_);destruct Last as [Z _];lia).
 rewrite D in Mode.
 intros l W V. split;[congruence|]. intro B.
 destruct (proj1 W) as [Y Z].
 set (u:=(l-14)%nat).
 assert (U:(u<4)%nat) by (unfold u;lia).
 assert (Id:l=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in W,V|-*.
 pose proof (NpcDeepLoadTlbPriority.unique init env s j k q h m n a p i u P NA ltac:(lia) Q Pa X A C Tag Last U W V) as Unique.
 pose proof (proj2(proj2 S0)) as Permit. fold i old in Permit.
 apply (NpcDeepLoadTlbRecord.translated init env s j i p u _ P Slot Range U V Permit D B).
 - rewrite <-VA. exact (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ Pk
    ltac:(intros y z G;apply NA;lia) Q Pa (proj1 Last) (proj1 W) (proj1(proj2 W))).
 - exact (NpcDeepLoadTlbOwner.assigned _ _ _ _ _ p u P Slot (proj2 Range) U V Permit D Unique).
Qed.
Lemma mapped k b :
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 (PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0) ->
 PipelineLoadReport.safe env s j -> inputs.
Proof. intros Fin C. exact (mapped_pending k b Fin (request k b Fin C)). Qed.
Lemma origin:PipelineLoadReport.safe env s j -> inputs -> PipelineLoadPayload.origin env s j.
Proof.
 intros S0 A. exact (PipelineLoadAgRoute.origin _ _ _ _ L E N F I K S0
  (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K
   (PipelineLoadReturned.reduce _ _ _ _ L N0 (discharge A)))).
Qed.
Theorem priority :
 (PipelineLoadReport.safe env s j -> inputs) ->
 (PipelineLoadReport.safe env s j -> bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j) ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof.
 intros D C. apply (PipelineLoadWrite.priority _ _ _ _ L E N F I K).
 - intro S0. exact (origin S0 (D S0)).
 - intros S0 NZ. exact (proj2 (PipelineLoadChosen.data _ _ _ _ L E N F I K S0
    (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K
     (PipelineLoadReturned.reduce _ _ _ _ L N0 (discharge (D S0))))) (C S0 NZ) NZ).
Qed.
Corollary discard k b : ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 StqStaMode.direct old=true -> (PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0) ->
 bitSlice x 7 12=0 ->
 ((forall r,(17<=r<=25 \/ 62<=r<=70)%nat -> PhysicalEvent.passes st r) <->
 PipelineLoadReport.safe env s j).
Proof.
 intros A B C D. apply priority;[intro;exact (direct k b A B C)|congruence].
Qed.
Theorem checker:(PipelineLoadChecker.ready env s j ->
 inputs /\ PipelineLoadChosen.responses env s j /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros X. apply (PipelineLoadReturned.checker _ _ _ _ L E N0 F I K).
 intros W. destruct (X W) as [A B]. exact (conj (discharge A) B).
Qed.
End Report.
End PipelineLoadWindow.

