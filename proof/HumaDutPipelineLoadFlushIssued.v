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
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineLoadHeld HumaDutPrf HumaDutPipelineWriteConflict
 HumaDutStateNextProducer HumaDutExLoadReplay HumaDutWbRobEdge HumaDutWbRobTransition.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneRecovery.
From Huma Require Import 
 HumaDutCsrPathFreeRetire HumaDutCsrPathGpr HumaDutPipelineDestination 
 HumaDutPipelineLoadAddress HumaDutGprCommit HumaDutCsrIrq 
 HumaDutPipelineLoadReplay HumaDutPipelineLoadChannel HumaDutPipelineLoadPf 
 HumaDutPipelineLoadAgReady HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep 
 HumaDutNpcDeepLdState HumaDutNpcDeepLdAg HumaDutNpcDeepLdIqAgAge 
 HumaDutWbRobHistory HumaDutCsrPathIqLoadTag HumaDutCsrPathIqLoadSelect 
 HumaDutCsrPathIqLoadPropagate HumaDutNpcDeepLdIqAgDest HumaDutExLoadQueue 
 HumaDutExLoadTree HumaDutExLoadPaths HumaDutExLoadFinal 
 HumaDutExLoadMux HumaDutReadZero HumaDutPipelineLoadReturn 
 HumaDutPipelineLoadTag HumaDutPipelineLoadGuard.
From Huma Require Import HumaDutLdEnable HumaDutCsrIrq HumaDutPipelineLoadFlushPorts HumaDutPipelineLoadFieldReference HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPf HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal.
From Huma Require Import HumaDutGprPositiveOp HumaDutGprPositivePins.
Module PipelineLoadFlushIssued.
Import WbRobRetained PipelineLoadChannel.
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
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let a:=Prf.preg old i.
Lemma after k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 (0<k<j)%nat /\ WbRobRetained.unallocated s k j n /\
 (forall p,(k<=p<j)%nat -> DutTrace.signal (env p) reset_n_id 1 1 /\
 LoadLogic.flag (fst(s p)) 89879=false /\ RobRecover.resident (fst(s(S p))) n) /\
 WbRobEdge.ready (fst(s(S k))) n.
Proof.
 intro Fin.
 destruct (PipelineLoadPfDemand.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (Tag&t&m&O&A&D&p&P&Clear&Cause&_).
 fold old i n in Tag,O,A,P,Cause,D.
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L0 N) as B.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (_&J&_). destruct O as [[_ [Run U]] _].
 assert (Lp:=WbRobRetained.prefix _ _ _ _ p L0 ltac:(lia)).
 assert (Bp:StqFastTypeQPlain.no_atomic s p) by (intros aa bb H;apply B;lia).
 assert (Ap:WbRobNonzero.allocated_lane s p n t m).
 { destruct A as [[T0 [Y _]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. apply U;lia. }
 assert (No:~NpcDeepPartSource.read_sc (fst(s p)) n).
 { intro X.
   destruct (NpcDeepTagUnited.shared _ _ _ _ Lp Bp (FrontRetired.pending _ _ _ _ Lp Bp)) as (_&_&W&_).
   pose proof (NpcDeepLdIqSc.stored _ _ _ _ _ _ _ Lp Ap J
       (NpcDeepLdIqSc.source _ _ _ _ _ Lp ltac:(lia) (W p ltac:(lia) (proj1 (Run p ltac:(lia)))) X)) as R.
   congruence. }
 assert (Start:ExLoadLast.winner (fst(s p)) (Z.of_nat n)<>None).
 { destruct Cause as [Y|Y].
   - exfalso. exact (PipelineLoadPfExclusive.only _ _ _ _ _ _ _ Lp Bp J Ap D Y).
   - exact (PipelineLoadPfClaim.winner _ _ _ _ _ Lp No Y). }

 rewrite Tag in Fin. destruct Fin as [T [_ Y]].
 assert (G:(p<=k)%nat).
 { destruct (le_gt_dec p k);[assumption|]. exfalso. exact (Start (proj2 (Y p ltac:(lia)))). }
 split;[lia|]. split;[intros r X;apply U;lia|]. split;[intros r X;apply Run;lia|].
 exact (WbRobRetained.preserve _ _ _ (S p) j n L0 ltac:(lia) J
  (fun r X=>U r ltac:(lia)) (proj2 Clear) (S k) ltac:(lia)).
Qed.
Theorem nonzero:bitSlice x 7 12<>0 -> Prf.preg old i<>0.
Proof.
 intro Ne.
 
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E _ _
  (CsrPathSnapAllow.clean _ _ _ _ _ P (or_intror (StqFastTypeQNoA.plain _ _ _ _ P N)))).
 - assert (Y:GprCommit.destination old i=bitSlice x 7 12).
   { pose proof (StqFastTypeRetire.clean _ _ _ _ i L B E Tr) as Clean.
     pose proof (proj1 (proj1 (orb_false_iff _ _) Tr)) as U.
     unfold x,old,i in *. destruct j as [|j0];[contradiction|].
     rewrite (GprPositive.destination _ _ _ _ _ P B),Clean,U;[reflexivity|].
     unfold GprPositiveOp.writer,GprPositivePins.codes. cbn [In]. right;right;right;right;left;symmetry;exact O. }
   fold old i x in Y. assert (D:GprCommit.destination old i<>0) by congruence.
   assert (W:forall u,DutTrace.legal init env s u -> GprOrigin.source s u i<>0 ->
    GprCommit.destination (fst(s u)) i=GprOrigin.destination (GprOrigin.source s u i)
       (RobFlags.exceptions (fst(s u)) i) (CsrIrq.taken (fst(s u)))).
   { intros [|u] G X;[contradiction|exact (GprOrigin.exact_destination _ _ _ _ _ G B)]. }
   rewrite <- (W j P NZ). exact D.
 - intros t m A. fold old i n in A.
  assert (Ty:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=5).
 { pose proof (StqFastTypeReplay.row _ _ _ _ n P) as V0.
   pose proof (StqFastTypeNormal.clear _ _ _ _ _ L B E Tr) as Cl.
   pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Z.
   change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in Z.
   change (StqFastTypeEval.classes (x mod 128) (StqWrite.cut (GprOrigin.source s j i) 109 5)
    (StqFastTypeReplay.blocked (GprOrigin.source s j i)=?0)) in V0.
   destruct V0 as [_ V0]. rewrite Cl,O,Z in V0. now apply Z.eqb_eq. }

   refine (PipelineDestination.ordinary_kind _ _ _ t m
     (WbRobRetained.prefix _ _ _ _ t P ltac:(pose proof (proj1(proj1 A));lia))
     (proj1 (proj1 (proj2 A))) _). congruence.
Qed.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Lemma tag:a<>0 -> CsrPathIqLoadTag.destination data q=a.
Proof.
 intros NZ. destruct (after _ _ T) as (Time&U&_).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (prefix _ _ _ _ k P ltac:(lia)) as Lj.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (WbRobRetained.slot_tag _ _ i H V I0) as Z0. change (a=recorded_tag (fst(s j)) n) in Z0.
 pose proof (proj1 (RobPort.coordinates _ _ V I0)) as J. fold old n in J.
 pose proof (proj1 (WbRobHistory.tags _ _ _ k j n P ltac:(lia) J U ltac:(congruence)) k ltac:(lia)) as Tag.
 rewrite <-Z0 in Tag. 
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Lj (proj1 (proj2 T))) as [Q Idx].
 unfold old,i in Idx. rewrite (proj1 (PipelineLoadPfDemand.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K))) in Idx.
 pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ Lj (proj1 (proj2 T))) as Ret.
 fold data q in Q,Idx,Ret. 
 assert (Sent:NpcDeepLdAg.sent data q=true).
 { unfold NpcDeepLdResponse.returning,NpcDeepLdKeep.state in Ret.
   unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. rewrite !orb_true_iff,!Z.eqb_eq in Ret.
   rewrite andb_true_iff,!negb_true_iff,!Z.eqb_neq. lia. }
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 destruct (NpcDeepLdIqAgAge.origin _ _ _ k q n (prefix _ _ _ _ (S k) L ltac:(lia))
   ltac:(intros u l B;apply NA;lia) (proj1 Time) Q Sent Idx) as (v&t&W&Y&X&G).
 unfold data. rewrite <-Tag,<-G,(CsrPathIqLoadPropagate.propagated _ _ _ _ _ _ _ Lj Q W).
 destruct W as [_ [A [C [D _]]]].
 rewrite Z.mod_small by (apply (bitSlice_bounds 11 18)).
 rewrite (CsrPathIqLoadSelect.on_trace _ _ _ t _ (prefix _ _ _ _ t L ltac:(lia)) Q D).
 exact (NpcDeepLdIqAgDest.same _ _ _ t n q (prefix _ _ _ _ (S t) L ltac:(lia))
   ltac:(intros u l B;apply NA;lia) ltac:(lia) Q D X Y).
Qed.
Theorem writes:a<>0 -> live data q=true ->
 forall c e,In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) ->
 LoadLogic.flag data (ReadZero.id(ExLoadMux.ld c))=true -> port data q e ->
 StateNextProducer.mem_result data n a (ExLoadQueue.response data (snd e)).
Proof.
 intros NZ Y c e P W D.
 destruct (after _ _ T) as (Time&U&R&_).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lj.
 destruct (R k ltac:(lia)) as [Run [G _]].
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Lj (proj1 (proj2 T))) as [Q Idx].
 unfold old,i in Idx. rewrite (proj1 (PipelineLoadPfDemand.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K))) in Idx.
 exact (PipelineLoadChannel.result _ _ _ _ _ _ _ _ _ Lj Q P W D
   (WbRobCommit.running _ _ _ _ Lj Run) G (PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr (StqFastTypeStore.load_opcode _ K) T)
   Y Idx (tag NZ) NZ).
Qed.
Hypothesis NZ:bitSlice x 7 12<>0.
Theorem available:0<=q<64 /\ NpcDeepLdAg.sent data q=true /\
 LdOwnerRead.index data q=Z.of_nat n /\ live data q=true /\ a<>0.
Proof.
 destruct (after _ _ T) as (Time&U&R&Done).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T))) as [Q Idx].
 unfold old,i in Idx. destruct (PipelineLoadPfDemand.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as [Tag (t&m&O&_)].
 rewrite Tag in Idx.
 pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ P (proj1 (proj2 T))) as Ret.
 fold data q in Q,Idx,Ret.
 assert (Sent:NpcDeepLdAg.sent data q=true).
 { unfold NpcDeepLdResponse.returning,NpcDeepLdKeep.state in Ret.
   unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. rewrite !orb_true_iff,!Z.eqb_eq in Ret.
   rewrite andb_true_iff,!negb_true_iff,!Z.eqb_neq. lia. }
 split;[exact Q|]. split;[exact Sent|]. split;[exact Idx|]. split.
 - exact (PipelineLoadGuard.alive _ _ _ _ k n q t m L (StqFastTypeQNoA.plain _ _ _ _ L N0)
     Time Q (proj1 (andb_prop _ _ Sent)) Idx O U).
 - exact (nonzero NZ).
Qed.
Theorem issued:exists z,StateNextProducer.mem_result data n a z.
Proof.
 destruct available as (_&_&_&Y&A).
 destruct (PipelineLoadChannel.channel _ _ _ _ _ _ (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia))
   (proj1(proj2 T))) as (c&e&M&W&D).
 exists (ExLoadQueue.response data (snd e)).
 exact (writes A Y c e M W D).
Qed.
End Report.
End PipelineLoadFlushIssued.
