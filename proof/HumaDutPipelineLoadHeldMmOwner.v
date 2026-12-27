From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmLdq HumaDutLdOwnerUpdate.
Module PipelineLoadHeldMmOwner.
Import PipelineLoadHeldMmLdq PipelineLoadHeldMmReq ExLoadAgUpdate.
Definition stable (s:nat->IFF) u k q:=flag (fst(s u)) 157114=true /\ idx (fst(s u))=q /\
 forall t,(u<=t<k)%nat -> LdOwnerUpdate.allocated (fst(s t)) q=false /\ accepted (fst(s t)) q=false.
Lemma stays init env s k u q:DutTrace.legal init env s k -> (u<=k)%nat -> 0<=q<64 ->
 stable s u k q -> code (fst(s u))=stored (fst(s k)) q.
Proof.
 induction k as [|p IH];intros L P Q [A [B X]].
 - assert (u=0)%nat by lia. subst u. rewrite (fresh _ _ _ _ L A),B. reflexivity.
 - destruct (Nat.eq_dec u (S p)) as [->|D];[rewrite (fresh _ _ _ _ L A),B;reflexivity|].
   destruct (X p ltac:(lia)) as [F G].
   unfold stored. rewrite (on_trace _ _ _ _ q L Q),F,G.
   unfold stored. rewrite Zmod_mod.
   apply (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) Q). split;[exact A|split;[exact B|intros;apply X;lia]].
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads op=true.
Theorem matches k b u:ExLoadLast.final s j n k b -> (u<=k)%nat ->
 stable s u k (ExLoadAgIssue.slot (fst(s k)) b) -> op=3+4096*code (fst(s u)).
Proof.
 intros T P X. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as Q.
 rewrite (stays _ _ _ _ _ _ M P Q X).
 destruct (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ T) as (r&c&v&a&G&_&AG&U).
 destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T G) as [<- <-].
 rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M Q AG).
 rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
 change (f3 (fst(s a)) (ExLoadAgIssue.slot (fst(s k)) b)=LoadHistory.funct3 op) in U.
 rewrite U. unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [Z0|[Z0|[Z0|[Z0|Z0]]]];rewrite <-Z0;reflexivity.
Qed.
End Report.
End PipelineLoadHeldMmOwner.
