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
Module PipelineLoadFormat.
Import WbRobRetained.
Definition boundary st q:=NpcDeepLdKeep.state st q=9 -> ~PipelineLoadEqual.different st q.
Definition selected st q:=if PipelineLoadWordMux.device st q then word st 268370
 else if NpcDeepLdKeep.state st q=?9 then NpcDeepLdIqLsuMux.result st q else NpcDeepLdIqLsuResult.value st q.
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

Let op:=LoadHistory.key x.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Lemma localize:bitSlice x 7 12<>0 -> boundary data q -> PipelineLoadBus.accepts env s j k.
Proof.
 intros NZ D r R S0 Y V.
 destruct (PipelineLoadIssued.available _ _ _ _ L E N0 F I K k b T Safe NZ) as (A&B&X&_).
 pose proof (proj1 T) as Time.
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as P.
 pose proof (proj1 (PipelineLoadReplay.after _ _ _ _ L E N0 F I K k b T)) as Time0.
 assert (NA:StqFastTypeQPlain.no_atomic s k).
 { intros p l G. apply (StqFastTypeQNoA.plain _ _ _ _ L N0). lia. }
 destruct (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA)) as [Dr [_ G]].
 assert (O:forall u,0<=u<64 -> NpcDeepLdWindow.active s k u).
 { intros u W. exact (NpcDeepLdIssue.maintained _ _ _ _ _ P W Dr G (CsrPathIqLoadPending.closes _ _ _ _ P NA)). }
 pose proof (NpcDeepLdDistinct.exclusive _ _ _ k q r _ (prefix _ _ _ _ (S k) L ltac:(lia)) (proj1 Time0)
   A (O _ A) (proj1 (andb_prop _ _ B)) X R (O _ R) (proj1 (andb_prop _ _ S0)) Y) as H.
 subst r. exact (D V).
Qed.
Lemma source:PipelineLoadReply.payload data q=selected data q.
Proof.
 pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
 destruct (ExLoadMux.frame _ _ _ _ P) as [d [H U]].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
 pose proof (PipelineLoadDevicePort.writing _ _ _ _ _ _ P (proj1(proj2 T))) as W.
 unfold PipelineLoadReply.payload,selected,q,data.
 rewrite (PipelineLoadSaved.source _ _ _ H U B W).
 destruct (PipelineLoadWordMux.device _ _) eqn:G;[|reflexivity].
 rewrite (PipelineLoadDevicePort.active _ _ _ H B G). reflexivity.
Qed.
Theorem device:PipelineLoadWordMux.device data q=true ->
 (PipelineLoadRetired.response env s j <->
 (bitSlice x 7 12<>0 -> word data 268370=PipelineLoadExtract.extract op (word data 268370))).
Proof.
 intro Device. pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
 pose proof (PipelineLoadDevicePort.active _ _ _ H B Device) as St.
 assert (Bound:boundary data q) by (intro G;unfold q,data in G;congruence).
 rewrite (PipelineLoadBus.response _ _ _ _ L E N0 F I K Q Safe k b T (fun NZ=>localize NZ Bound)).
 unfold PipelineLoadBus.correct,PipelineLoadWord.decoded. fold i x op data q.
 rewrite source. unfold selected. rewrite Device.
 unfold q,data in *. rewrite (PipelineLoadDevice.device _ _ _ H B Device).
 pose proof (proj1 (PipelineLoadMatch.fields _ _ _ _ L E N0 F I K Q Safe k b T)) as V.
 set (va:=PipelineLoadEffective.address env s j) in *.
 assert (Y:PipelineLoadRealign.position (word (fst(s k)) 268370) (word (fst(s k)) (LdOwnerRead.ff (ExLoadAgIssue.slot (fst(s k)) b) 21))=
     PipelineLoadRealign.position (word (fst(s k)) 268370) va).
 { unfold PipelineLoadRealign.position,PipelineLoadRealign.off. rewrite <-V. unfold PipelineLoadPaVa.current.
   rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 1073741824;reflexivity). reflexivity. }
 rewrite Y. unfold op,va,x,i. rewrite (PipelineLoadForward.aligned _ _ _ _ L E N F I K Safe).
 rewrite Z.mod_small by exact (proj1 (PhysicalPc.get d _ H 268370 32 871 1107 ltac:(vm_compute;auto))).
 reflexivity.
Qed.
End Report.
End PipelineLoadFormat.

