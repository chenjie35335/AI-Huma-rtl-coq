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
Module PipelineLoadHeldMmCollision.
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
Definition collision u t v q:=
 (idx (fst(s v))<>q /\ exists w,(u<w<t)%nat /\ last s (t-1)%nat w /\ idx (fst(s w))=q) \/
 (idx (fst(s v))=q /\ exists r,(v<=r<t-1)%nat /\ LdOwnerUpdate.allocated (fst(s r)) q=true).
Lemma conflict k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in let p:=(t-2)%nat in
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 forall u,issue s u p -> forall v,last s u v -> ~stable s v k q -> collision u t v q.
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
 intros v J Bad. destruct I as [B _].
 pose proof (PipelineLoadHeldMmSame.positive _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ u M ltac:(lia)) Y F J) as PV.
 destruct (Z.eq_dec (idx (fst(s v))) q) as [Same|Diff].
 2:{ left. split;[exact Diff|].
     destruct (PipelineLoadHeldMmControl.control _ _ _ H Q D) as [X [Rx Eq]].
     destruct (PipelineLoadHeldMmUncEdge.step _ _ _ _ Mt X Rx) as [P1 [F1 [G1 _]]].
     destruct (latest _ _ _ _ (DutEdge.previous _ _ _ _ Mt) P1 (conj F1 G1)) as [w [Last _]].
     pose proof (PipelineLoadHeldMmIndex.last_slot _ _ _ _ _ Mt X Rx Last) as Id.
     assert (IQ:idx (fst(s w))=q) by (rewrite <-Id;exact Eq).
     exists w. replace (S(S p)-1)%nat with (S p) by lia.
     split;[|exact (conj Last IQ)].
     destruct Last as [C [G Z]]. destruct (le_lt_dec w u) as [W0|W0];[|lia].
     assert (R0:last s u w) by (split;[exact W0|split;[exact G|intros;apply Z;lia]]).
     rewrite (unique _ _ _ _ R0 J) in IQ. contradiction. }
 right. split;[exact Same|].
 destruct (PipelineLoadHeldMmRace.scan (fun r=>LdOwnerUpdate.allocated (fst(s r)) q) v (S(S p)-1)%nat) as [X|A0];[exact X|].
 assert (U:forall r,(v<=r<k)%nat -> LdOwnerUpdate.allocated (fst(s r)) q=false).
 { intros r Rr. destruct (lt_dec r (S p)) as [C|C];[apply A0;lia|].
   pose proof (WbRobRetained.prefix _ _ _ _ (S r) M ltac:(lia)) as Mr.
   refine (NpcDeepLdIqLsuBack.fresh _ _ _ _ q Mr (StqFastTypeQNoA.plain _ _ _ _ Mr _) Q _).
   - intros a m Tr0;apply N0;destruct Fin;lia.
   - destruct (Nat.eq_dec r (S p)) as [Er|Er].
     + subst r. unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in V. rewrite V. reflexivity.
     + destruct (PipelineLoadWordMux.device (fst(s k)) q);[lia|].
       destruct S0 as [[Z [_ O1]] _]. apply PipelineLoadHeldWindow.sent. apply O1;lia. }
 exfalso. apply Bad. destruct J as [C [G Z]]. split;[exact G|split;[exact Same|]].
 clear A0.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ v M ltac:(lia))) as [dv Hv].
 assert (A0:NpcDeepLdKeep.state (fst(s v)) q<>1).
 { rewrite <- Same, (PipelineLoadHeldMmWait.waiting _ _ Hv G). discriminate. }
 assert (N1:StqFastTypeQNoA.rv32im s k) by (intros a m Rr;apply N0;destruct Fin;lia).
 intros r Rr. split;[apply U;exact Rr|].
 exact (PipelineLoadHeldMmAg.no_second _ _ _ _ _ _ M N1 PV Q A0 U r Rr).
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> collision u t v q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmRace.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y f R D;
 refine (C O Z k b Fin t S0 A W u I v V _ R D).
 - destruct Y as [[_ [w [B [[_ [G _]] _]]]]|[_ G]].
   + left. exists w. exact (conj B G).
   + right. exact G.
 - apply (conflict _ _ _ Fin S0 A W u I v V). intro J. apply D.
   destruct (PipelineLoadHeldMmUncFinal.origin _ _ _ _ L k b t Fin S0 A W u I) as [T _].
   assert (P:(v<=k)%nat) by (destruct V;lia).
   pose proof (PipelineLoadHeldMmOwner.matches _ _ _ _ L E N Tr K k b v Fin P J) as G.
   rewrite (fresh _ _ _ _ (WbRobRetained.prefix _ _ _ _ v L ltac:(destruct Fin;lia)) (proj1 (proj2 V))) in G.
   exact G.
Qed.
End Report.
End PipelineLoadHeldMmCollision.
