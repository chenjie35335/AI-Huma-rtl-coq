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
Module PipelineLoadReturned.
Lemma valid init env s k r b :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) ->
 0<=r -> ExLoadLast.issued (fst(s k)) r b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 NpcDeepLdIqLsuFault.failed (fst(s k)) q=false ->
 word (fst(s k)) (LdOwnerRead.ff q 8)=1.
Proof.
 intros L N R T q F.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P T)) as Q.
 pose proof (PipelineLoadAgReady.sent _ _ _ _ _ _ P T) as B.
 replace r with (Z.of_nat (Z.to_nat r)) in T by lia.
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ L N T) as (h&m&a&l&W&_).
 exact (proj1 (PipelineLoadPaCertain.translated _ _ _ _ _ _ _ L N Q W B F)).
Qed.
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
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Definition prerequisites :=
 exists k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 NpcDeepLdIqLsuFault.failed (fst(s k)) q=false /\
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 (snd (AddMove.version old j i x)<>0 ->
 PipelineStoreBoth.pending env s h (snd (AddMove.version old j i x)) (Nat.pred a))) /\
 forall h a p,ExLoadAgHistory.paired s k q (S h) a -> PipelineLoadPaHistory.last s q a k p ->
 PipelineLoadPaRoute.mapped (fst(s p)) old i q (PipelineLoadEffective.address env s j).
Theorem reduce:prerequisites -> PipelineLoadOperand.prerequisites env s j.
Proof.
 intros (k&b&Fin&No&Rest). exists k,b. split;[exact Fin|]. split;[|exact Rest].
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct Fin as [T [A _]].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as Z.
 refine (valid init env s k _ b (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia))
   ltac:(intros a m T0;apply Z;lia) _ A No).
 exact (proj1 (bitSlice_bounds 27 34 _)).
Qed.
Theorem checker:(PipelineLoadChecker.ready env s j ->
 prerequisites /\ PipelineLoadChosen.responses env s j /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros X. apply (PipelineLoadOperand.checker _ _ _ _ L E N0 F I K).
 intros W. destruct (X W) as [A B]. exact (conj (reduce A) B).
Qed.
End Report.
End PipelineLoadReturned.
