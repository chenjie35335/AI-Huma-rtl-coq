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
Module PipelineLoadHeldMmSplit.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Hypothesis L:DutTrace.legal init env s (S j).
Definition source k q t:=
 NpcDeepLdKeep.state (fst(s k)) q<>9 /\
 (if PipelineLoadWordMux.device (fst(s k)) q then t=k else
   PipelineLoadHeldWindow.origin s q t k /\ PipelineLoadWordMux.device (fst(s t)) q=true).
Definition checks:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 forall t,source k (ExLoadAgIssue.slot (fst(s k)) b) t -> PipelineLoadHeldMmFinal.check env s j t.
Lemma per k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadSplit.devices env s j k q <->
  forall t,source k q t -> PipelineLoadHeldMmFinal.check env s j t).
Proof.
 intros Fin q.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q. fold q in Q.
 assert (P:(0<k)%nat).
 { destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|lia]. }
 unfold PipelineLoadSplit.devices,source. cbv zeta.
 destruct (PipelineLoadWordMux.device (fst(s k)) q) eqn:D.
 - rewrite (PipelineLoadHeldMmFinal.exact _ _ _ _ _ _ M P Q D).
   split;[intros F t [V ->];auto|intros F V;apply F;auto].
 - unfold PipelineLoadHeldAutomatic.check.
   split.
   + intros F t [V [O A]]. destruct O as [T R].
     apply (proj1 (PipelineLoadHeldMmFinal.exact _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t M ltac:(lia)) ltac:(lia) Q A)).
     exact (F V t (conj T R) A).
   + intros F V t O A. destruct O as [T R].
     apply (proj2 (PipelineLoadHeldMmFinal.exact _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ t M ltac:(lia)) ltac:(lia) Q A)).
     exact (F t (conj V (conj (conj T R) A))).
Qed.
Theorem exact:PipelineLoadSplit.device_checks env s j <-> checks.
Proof.
 split;intros F Z k b Fin.
 - exact (proj1 (per k b Fin) (F Z k b Fin)).
 - exact (proj2 (per k b Fin) (F Z k b Fin)).
Qed.
End Report.
End PipelineLoadHeldMmSplit.
