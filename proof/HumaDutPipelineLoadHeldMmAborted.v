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
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmReduce
 HumaDutPipelineLoadHeldMmLdq HumaDutCapture HumaDutNpcDeepLdIqLsuSticky.
Import NativeStore PipelineLoadHeldMmReq.
From Huma Require Import HumaDutPipelineLoadHeldMmUncStart HumaDutPipelineLoadHeldMmUncRoute.
From Huma Require Import HumaDutPipelineLoadHeldMmGap HumaDutPipelineLoadHeldMmControl HumaDutPipelineLoadHeldMmIndex HumaDutPipelineLoadHeldMmAg.
From Huma Require Import HumaDutPipelineLoadHeldMmUnc HumaDutPipelineLoadHeldMmUncEdge HumaDutEdge HumaDutLdOwnerUpdate HumaDutPipelineLoadHeldMmUncFinal.
From Huma Require Import HumaDutPipelineLoadHeldMmWait.
From Huma Require Import HumaDutPipelineLoadHeldMmSame HumaDutPipelineLoadHeldWindow HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdAg.
From Huma Require Import HumaDutPipelineLoadHeldMmRace.
From Huma Require Import HumaDutPipelineLoadHeldMmCollision HumaDutPipelineLoadHeldMmStop.
Module PipelineLoadHeldMmAborted.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmOwner PipelineLoadHeldMmUncRoute
 PipelineLoadHeldMmReduce PipelineLoadHeldMmLdq PipelineLoadHeldMmAxi PipelinePeripheral.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Hypothesis L:DutTrace.legal init env s (S j).
Definition collision u t v q:=
 (idx (fst(s v))<>q /\ exists w,(u<w<t)%nat /\ last s (t-1)%nat w /\ idx (fst(s w))=q /\ PipelineLoadHeldMmStop.aborted s u w) \/
 (idx (fst(s v))=q /\ exists r,(v<=r<t-1)%nat /\ LdOwnerUpdate.allocated (fst(s r)) q=true).
Lemma conflict k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in let p:=(t-2)%nat in
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 forall u,issue s u p -> forall v,last s u v -> PipelineLoadHeldMmCollision.collision s u t v q -> collision u t v q.
Proof.
 intros Fin S1. pose proof S1 as [_ S0].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 assert (P:(0<k)%nat).
 { destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate X|lia]. }
 assert (R:(0<t<=k)%nat /\ PipelineLoadWordMux.device (fst(s t)) q=true).
 { destruct (PipelineLoadWordMux.device (fst(s k)) q) eqn:D;[subst t;split;[lia|exact D]|].
   destruct S0 as [[T _] A]. split;[lia|exact A]. }
 destruct R as [T D]. destruct t as [|p];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) M ltac:(lia)) as Mt.
 destruct (Frame.at_edge _ _ _ _ Mt) as [d H].
 pose proof (PipelineLoadDevicePort.active _ _ _ H Q D) as V.
 assert (R:NpcDeepLdWindow.present s q (S p)=true).
 { unfold NpcDeepLdWindow.present,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in V. rewrite V. reflexivity. }
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ q Mt Q R)) as T0.
 destruct p as [|p];[lia|].
 cbv zeta. replace (S(S p)-2)%nat with p by lia. intros A W u I.
 destruct (PipelineLoadHeldMmUncStart.request _ _ _ _ _ Mt (PipelineLoadHeldMmFlag.held _ _ _ H Q D) A W I) as [Y F].
 intros v J [[Diff (w&U&Last&Eq)]|Same];[|right;exact Same].
 left. split;[exact Diff|]. exists w. split;[exact U|split;[exact Last|split;[exact Eq|]]].
 exact (PipelineLoadHeldMmStop.stop _ _ _ _ _ _ Mt (PipelineLoadHeldMmFlag.held _ _ _ H Q D)
   A I (proj1 F) U (proj1 (proj2 Last))).
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> collision u t v q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmCollision.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y f R D;
 refine (C O Z k b Fin t S0 A W u I v V _ R D).
 - destruct Y as [[Diff (w&U&Last&Eq&X)]|Same];[|right;exact Same].
   left. split;[exact Diff|]. exists w. exact (conj U (conj Last Eq)).
 - exact (conflict _ _ _ Fin S0 A W u I v V Y).
Qed.
End Report.
End PipelineLoadHeldMmAborted.
