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
Module PipelineLoadHeldMmUncFinal.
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
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun a m T=>N0 a m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads op=true.
Definition field v:=ExLoadAgUpdate.stored (fst(s v)) (idx (fst(s v))).
Definition boundary k q p:=
 let d:=fst(s p) in
 (flag (env p) 9=true -> flag d 194018=true -> valid op (word (env p) 10)) /\
 (flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> ~stable s v k q -> let f:=field v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488))).
Definition checks:=op<>8195 -> bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in forall t,source s k q t -> boundary k q (t-2)%nat.
Lemma origin k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let p:=(t-2)%nat in
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 forall u,issue s u p -> (u<=k)%nat /\ exists v,last s u v /\ code (fst(s u))=field v.
Proof.
 intros Fin [_ S0].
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
 assert (U:(u<=k)%nat) by (destruct I;lia).
 exact (conj U (latest _ _ _ _ (WbRobRetained.prefix _ _ _ _ u M U) Y F)).
Qed.
Theorem exact:PipelineLoadHeldMmReduce.checks env s j <-> checks.
Proof.
 split;intros F O Z k b Fin q t S0;destruct (F O Z k b Fin t S0) as [B C];split;[exact B| |exact B|].
 - intros A W u I v V _. cbv zeta. intros Y D.
   destruct (origin _ _ _ Fin S0 A W u I) as [T [r [R X]]].
   rewrite (unique _ _ _ _ R V) in X. specialize (C A W u I). rewrite X in C.
   refine (C _ Y D). intro J. apply D. rewrite <-X.
   exact (PipelineLoadHeldMmOwner.matches _ _ _ _ L E N Tr K k b u Fin T J).
 - intros A W u I _. cbv zeta. intros Y D.
   destruct (origin _ _ _ Fin S0 A W u I) as [T [v [V X]]].
   specialize (C A W u I v V). rewrite <-X in C. refine (C _ Y D). intro J. apply D. rewrite X.
   assert (P:(v<=k)%nat) by (destruct V;lia).
   pose proof (PipelineLoadHeldMmOwner.matches _ _ _ _ L E N Tr K k b v Fin P J) as G.
   rewrite (fresh _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(destruct Fin;lia)) (proj1 (proj2 V))) in G.
   exact G.
Qed.
End Report.
End PipelineLoadHeldMmUncFinal.
