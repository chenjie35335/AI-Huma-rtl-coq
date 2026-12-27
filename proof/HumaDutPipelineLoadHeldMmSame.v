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
Module PipelineLoadHeldMmSame.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmOwner PipelineLoadHeldMmUncRoute
 PipelineLoadHeldMmReduce PipelineLoadHeldMmLdq PipelineLoadHeldMmAxi PipelinePeripheral.
Lemma positive init env s u v:DutTrace.legal init env s u -> (0<u)%nat ->
 PipelineLoadHeldMmUnc.fires (fst(s u)) -> last s u v -> (0<v)%nat.
Proof.
 induction u as [|p IH];intros L P F [T [K G]];[lia|].
 destruct (Nat.eq_dec v (S p));[lia|].
 pose proof (G (S p) ltac:(lia)) as X.
 destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (PipelineLoadHeldMmUnc.prior _ _ H F X) as [A B].
 destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ L A B) as [Y [R [W Z]]].
 apply (IH (DutEdge.previous _ _ _ _ L) Y (conj R W)).
 split;[lia|split;[exact K|intros;apply G;lia]].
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
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun a m T=>N0 a m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads op=true.
Definition kept u t v k q:=
 (forall r,(u<r<t)%nat -> flag (fst(s r)) 157114=false) /\
 (forall r,(v<=r<k)%nat -> LdOwnerUpdate.allocated (fst(s r)) q=false).
Lemma same k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let p:=(t-2)%nat in
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 forall u,issue s u p -> forall v,last s u v -> kept u t v k (ExLoadAgIssue.slot (fst(s k)) b) ->
 stable s v k (ExLoadAgIssue.slot (fst(s k)) b).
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
 intros v J [No U]. destruct I as [B _].
 pose proof (positive _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ u M ltac:(lia)) Y F J) as PV.
 destruct J as [C [G Z]].
 destruct (PipelineLoadHeldMmControl.control _ _ _ H Q D) as [X [Rx Eq]].
 assert (Last:last s (S p) v).
 { split;[lia|split;[exact G|]]. intros r Rr. destruct (le_lt_dec r u);[apply Z|apply No];lia. }
 pose proof (PipelineLoadHeldMmIndex.last_slot _ _ _ _ _ Mt X Rx Last) as Id.
 split;[exact G|]. split;[rewrite <- Id;exact Eq|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v M ltac:(lia))) as [dv Hv].
 assert (A0:NpcDeepLdKeep.state (fst(s v)) q<>1).
 { rewrite <- Eq, Id, (PipelineLoadHeldMmWait.waiting _ _ Hv G). discriminate. }
 assert (N1:StqFastTypeQNoA.rv32im s k) by (intros a m Rr;apply N0;destruct Fin;lia).
 intros r Rr. split;[apply U;exact Rr|].
 exact (PipelineLoadHeldMmAg.no_second _ _ _ _ _ _ M N1 PV Q A0 U r Rr).
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> ~kept u t v k q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmGap.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y f R D;
 refine (C O Z k b Fin t S0 A W u I v V _ R D).
 - intro J. apply D.
   destruct (PipelineLoadHeldMmUncFinal.origin _ _ _ _ L k b t Fin S0 A W u I) as [T _].
   assert (P:(v<=k)%nat) by (destruct V;lia).
   pose proof (PipelineLoadHeldMmOwner.matches _ _ _ _ L E N Tr K k b v Fin P J) as G.
   rewrite (fresh _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(destruct Fin;lia)) (proj1 (proj2 V))) in G.
   exact G.
 - intro J. apply Y. exact (same _ _ _ Fin S0 A W u I v V J).
Qed.
End Report.
End PipelineLoadHeldMmSame.
