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
From Huma Require Import HumaDutPipelineLoadReady.
Module PipelineLoadMatch.
Lemma unique s j n k b p c: ExLoadLast.final s j n k b -> ExLoadLast.final s j n p c ->
 k=p /\ b=c.
Proof. exact (PipelineLoadReady.unique s j n k b p c). Qed.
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

Hypothesis Q:PipelineStoreWindow.quiet s j \/ bitSlice x 15 20=0.

Hypothesis Safe:PipelineLoadReport.safe env s j.
Lemma route:PipelineLoadAgRoute.prerequisites env s j.
Proof.
 exact (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K
    (PipelineLoadReturned.reduce _ _ _ _ L N0
     (PipelineLoadWindow.discharge _ _ _ _ L E N0 F I K
        (PipelineLoadRetired.supplied_all _ _ _ _ L E N0 F I K Q Safe)))).
Qed.
Lemma fields k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadPaVa.current (fst(s k)) q=PipelineLoadEffective.address env s j /\
 ExLoadAgUpdate.stored (fst(s k)) q=LoadHistory.funct3 (LoadHistory.key x) mod 8.
Proof.
 intros T q. destruct (PipelineLoadAgRoute.route _ _ _ _ L E N F I K Safe route) as (p&c&n&a&G&A&B&_&V&_).
 destruct (unique _ _ _ _ _ _ _ T G) as [<- <-].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 T)))) as R.
 split;[exact (eq_trans (PipelineLoadPaVa.retained _ _ _ _ _ _ _ P R A) V)|].
 unfold q,x,i. rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ P R A).
 rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ P (proj1 (proj2 T)) A)) in B.
 rewrite <- B. reflexivity.
Qed.
Theorem writes k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadRetired.response env s j <-> PipelineLoadWord.writes env s j k q).
Proof.
 intros T q. unfold q. rewrite <-(PipelineLoadWord.replay _ _ _ _ L E N F I K Safe k b T).
 rewrite (PipelineLoadChosen.data _ _ _ _ L E N F I K Safe route).
 unfold PipelineLoadRetired.response. split;[|tauto].
 intros W. destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z|Z];[|exact (W Z)].
 apply (proj1 (PipelineLoadChosen.data _ _ _ _ L E N F I K Safe route)).
 intros NZ. contradiction.
Qed.
End Report.
End PipelineLoadMatch.

