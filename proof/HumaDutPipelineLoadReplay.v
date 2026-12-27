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
Module PipelineLoadReplay.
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
Let a:=Prf.preg old i.
Lemma after k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 (0<k<j)%nat /\ WbRobRetained.unallocated s k j n /\
 (forall p,(k<=p<j)%nat -> DutTrace.signal (env p) reset_n_id 1 1 /\
 LoadLogic.flag (fst(s p)) 89879=false /\ RobRecover.resident (fst(s(S p))) n) /\
 WbRobEdge.ready (fst(s(S k))) n.
Proof.
 intro Fin.
 destruct (PipelineLoadPfDemand.required _ _ _ _ L E N F I K) as (Tag&t&m&O&A&D&p&P&Clear&Cause&_).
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
Theorem result k b z:
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 StateNextProducer.mem_result (fst(s k)) n a z ->
 ExLoadReplay.read s j i=z \/ PipelineWriteConflict.clash (fst(s k)) n.
Proof.
 intros T M. destruct (after _ _ T) as (Time&U&R&Done).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 pose proof (eq_sym (WbRobRetained.slot_tag _ _ i H V I0)) as Z0.
 assert (NZ:a<>0).
 { destruct M as (c&e&p&_&Y&_). unfold ExLoadReplay.hit in Y.
   apply andb_true_iff in Y as [Y Y0]. apply Z.eqb_eq in Y0.
   apply andb_true_iff in Y as [_ Y]. apply andb_true_iff in Y as [Y _].
   apply andb_true_iff in Y as [_ Y]. rewrite Y0 in Y. apply negb_true_iff in Y.
   exact (proj1 (Z.eqb_neq _ _) Y). }
 unfold ExLoadReplay.read. change ((if a =? 0 then 0 else ExLoadReplay.replay s a j)=z \/ PipelineWriteConflict.clash (fst(s k)) n). rewrite (proj2 (Z.eqb_neq a 0) NZ).
 exact (PipelineLoadHeld.result _ _ _ _ k n a z L (StqFastTypeQNoA.plain _ _ _ _ L N0)
   Time NZ Z0 M U R Done (WbRobCommit.running _ _ _ _ P (proj1 (proj2 E)))).
Qed.
End Report.
End PipelineLoadReplay.
