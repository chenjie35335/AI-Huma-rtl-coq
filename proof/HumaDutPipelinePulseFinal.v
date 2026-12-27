From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutPipelineLoadRetired HumaDutPipelineLoadWord HumaDutExLoadAgFinal
 HumaDutExLoadAgUpdate HumaDutPipelineLoadPaVa HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineLoadMatch HumaDutPipelineLoadReply HumaDutPipelineLoadConsensus.
From Huma Require Import HumaDutPipelineLoadBus HumaDutPipelineLoadReplay HumaDutPipelineLoadIssued
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdWindow HumaDutNpcDeepLdIssue HumaDutNpcDeepLdDistinct
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutCsrPathIqLoadPending HumaDutPipelineLoadEqual
 HumaDutPipelineLoadSaved HumaDutPipelineLoadDevicePort HumaDutPipelineLoadDevice HumaDutPipelineLoadForward
 HumaDutPipelineLoadWordMux HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutExLoadTree HumaDutExLoadMux HumaDutPc
 HumaDutNpcDeepLdIqLsuResult HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
Module PipelinePulseFinal.
Import PipelinePulseEvidence PipelinePulseCheck.
Lemma unique s j q k b r c:
 ExLoadLast.final s j q k b -> ExLoadLast.final s j q r c -> k=r /\ b=c.
Proof.
 intros [K [[_ (p&A&B)] U]] [R [[_ (l&D&E)] V]].
 destruct (Nat.lt_trichotomy k r) as [T|[T|T]].
 - destruct (U r ltac:(lia));congruence.
 - subst r. split;congruence.
 - destruct (V k ltac:(lia));congruence.
Qed.
Lemma paired s k q h a t r:
 ExLoadAgHistory.paired s k q (S h) a -> ExLoadAgHistory.paired s k q (S t) r ->
 h=t /\ a=r.
Proof.
 intros [X [_ [A [B C]]]] [Y [_ [D [E F]]]]. split;[congruence|].
 destruct (Nat.lt_trichotomy a r) as [T|[T|T]];[specialize (C r ltac:(lia))| |specialize (F a ltac:(lia))];congruence.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=snd (AddMove.version old j i x).
Let payload:=snd (StqDataVersion.rs2 old j i x).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Let n:=RobPhysical.index old i.
Definition route k b h a m l:=
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 ExLoadAgHistory.paired s k q (S h) a /\ WbRobNonzero.allocated_lane s (S k) n h m /\
 PipelineLoadAgOwner.issued env s a q h m l.
Lemma actual:exists k b h a m l,route k b h a m l.
Proof.
 destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&Fin).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
  fold old i in Fin. pose proof Fin as [T [W U]]. rewrite Tag in W.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 exists k,b,h,a,m,l. exact (conj Fin (conj Pa (conj Alloc D))).
Qed.
Lemma one k b h a m l:route k b h a m l ->
 (load_fault env s j <-> base<>0 /\ hit env s h base (Nat.pred a)).
Proof.
 intros [U [P _]]. split.
 - intros (r&c&V&t&d&Q&NZ&H).
   destruct (unique _ _ _ _ _ _ _ U V) as [<- <-].
   destruct (paired _ _ _ _ _ _ _ P Q) as [<- <-]. auto.
 - intros [NZ H]. exists k,b. split;[exact U|]. exists h,a. auto.
Qed.
Definition witness:=exists k b h a m l,route k b h a m l /\
 base<>0 /\ hit env s h base (Nat.pred a).
Lemma failure {X} (f:X->bool) xs:forallb f xs=false -> exists x,In x xs /\ f x=false.
Proof.
 induction xs as [|elt xs IH];[discriminate|]. cbn [forallb]. rewrite andb_false_iff.
 intros [H|H];[exists elt;auto using in_eq|].
 destruct (IH H) as (y&A&B). exists y. split;[now right|exact B].
Qed.
Lemma locate h v k:(k<j)%nat -> check s h v k=false -> hit env s h v k.
Proof.
 intros T A. unfold check in A.
 destruct (failure _ _ A) as (p&P&B). destruct (failure _ _ B) as (u&U&C).
 apply in_seq in P,U. apply negb_false_iff in C.
 unfold PipelinePulseCheck.bad in C;cbv zeta in C.
 rewrite andb_true_iff,Nat.leb_le,existsb_exists in C. destruct C as [H (z&Z&X)].
 apply in_seq in Z. set (q:=Z.of_nat z) in *. assert (Q:0<=q<64) by (unfold q;lia).
 assert (J:(PipelineWakeFind.stamp p u<j)%nat) by
  (unfold PipelineWakeFind.stamp;destruct (u<?4)%nat;lia).
 destruct (PipelineWakeFind.stamp p u) as [|[|r]] eqn:S0;try lia.
 exists p,u,r,q. split;[lia|]. split;[exact Q|].
 apply andb_prop in X as [Y M]. split;[exact Y|].
 split;[now apply woke_spec|].
 rewrite !andb_true_iff,Z.eqb_eq,conflict_spec in Y. destruct Y as [[V G] D].
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S r)) L ltac:(lia)) as R.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 destruct (PipelineLoadHazard.trace init env s r q R ltac:(intros a b W;apply NA;lia) Q V G D)
   as [F0 [M0|Z0]].
 - left. exact (conj V (conj G (conj D (conj F0 M0)))).
 - right. assert (Y:PipelineLoadHazard.wraps env s r q) by exact (conj V (conj G (conj F0 Z0))).
   pose proof (DutEdge.previous _ _ _ _ R) as Lr.
   assert (Nr:StqFastTypeQPlain.no_atomic s (S r)) by (intros a b W;apply NA;lia).
   exact (conj Y (conj (PipelineEpochScan.found _ _ _ _ _ Lr Nr Q Y)
     (PipelineEpochService.necessary _ _ _ _ _ Lr Nr Q Y))).
Qed.
Theorem classify:PipelineWalk.request env s j i x ->
 (PipelineLoadChecker.ready env s j -> bitSlice x 7 12<>0 -> PipelineLoadChosen.responses env s j) ->
 witness \/ (PhysicalChecker.checked st <-> PipelineLoadReport.safe env s j /\ ~KnownMismatch.seip env s j i).
Proof.
 intros W D. destruct actual as (k&b&h&a&m&l&R).
 enough (Z:(base<>0 /\ hit env s h base (Nat.pred a)) \/ ~load_fault env s j).
 { destruct Z as [A|A];[left;exists k,b,h,a,m,l;auto|right].
   exact (PipelinePulseEvidence.load _ _ _ _ L E N0 F I K W (fun _=>A) D). }
 rewrite (one _ _ _ _ _ _ R).
 destruct (Z.eq_dec base 0) as [B|B];[right;tauto|].
 destruct R as [[T _] [[_ [_ [A _]]] _]].
 destruct (check s h base (Nat.pred a)) eqn:X.
 - right. intros [_ H]. exact (proj1 (version init env s j L N0 h base (Nat.pred a) ltac:(lia)) X H).
 - left. split;[assumption|exact (locate h base (Nat.pred a) ltac:(lia) X)].
Qed.
End Report.
End PipelinePulseFinal.
