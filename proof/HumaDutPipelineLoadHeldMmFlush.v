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
From Huma Require Import HumaDutPipelineLoadHeldMmAborted HumaDutPipelineLoadHeldMmBefore HumaDutPipelineLoadHeldMmResident HumaDutPipelineLoadHeldMmTimeout HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineLoadHeldMmLive HumaDutPipelineLoadHeldMmReuse.
From Huma Require Import HumaDutPipelineLoadHeldMmRestart HumaDutPipelineLoadHeldMmHazard HumaDutPipelineLoadHeldMmRemoved.
From Huma Require Import HumaDutPipelineLoadHeldMmEvicted HumaDutPipelineLoadHeldMmDispatch HumaDutPipelineLoadHeldMmGrant.
From Huma Require Import HumaDutPipelineLoadHeldMmTag HumaDutPipelineLoadHeldMmOrdered.
From Huma Require Import HumaDutPipelineLoadHeldMmGapTime HumaDutPipelineLoadHeldMmStays HumaDutPipelineLoadHeldMmPrior.
From Huma Require Import HumaDutPipelineLoadHeldMmNoTag HumaDutPipelineLoadHeldMmOlder.
Module PipelineLoadHeldMmFlush.
Import PipelineLoadHeldMmDispatch.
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
Hypothesis N:StqFastTypeQNoA.rv32im s (S j).
Definition flushed u t v q:=
 exists a w,(u<a<w)%nat /\ (w<t)%nat /\ last s (t-1)%nat w /\ idx (fst(s w))=q /\
 PipelineLoadHeldMmRemoved.removed s v a /\ ordered s v /\ ordered s w /\
 flag (fst(s a)) 89879=true /\ (a+5<=w)%nat /\ delayed s a w.
Lemma conflict k b t:ExLoadLast.final s j n k b ->
 source s k (ExLoadAgIssue.slot (fst(s k)) b) t ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in let p:=(t-2)%nat in
 flag (fst(s p)) 194014=false -> flag (fst(s p)) 271549=false ->
 forall u,issue s u p -> forall v,last s u v -> PipelineLoadHeldMmOlder.older s u t v q -> flushed u t v q.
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
 intros v J Gate. destruct Gate as [[(a0&w&G&B&Last&Eq&Rem&O1&O2&Delay) _] _].
 pose proof (PipelineLoadHeldMmFlag.held _ _ _ H Q D) as Held.
 assert (G1:(u<w<S(S p))%nat) by lia.
 destruct (PipelineLoadHeldMmHazard.first _ _ _ _ _ _ _ Mt Held A I F J G1 (proj1 (proj2 Last)))
   as (r&Time&F0&J0&Act&X).
 destruct (PipelineLoadHeldMmTimeout.quiet _ _ _ _ _ Mt Held A I (S r) ltac:(lia)) as [Pow V0].
 replace (S r-1)%nat with r in Pow by lia.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S r)) Mt ltac:(lia)) as Mr.
 assert (N1:StqFastTypeQNoA.rv32im s (S(S r))) by (intros z m B0;apply N;destruct Fin;lia).
 pose proof (PipelineLoadHeldMmRemoved.drop _ _ _ _ _ Mr N1 ltac:(lia) F0 J0 Pow V0 Act X) as Drop.
 pose proof (PipelineLoadHeldMmStays.mask _ _ _ _ _ Mr N1 ltac:(lia) F0 J0 Pow V0 Act X) as Alive.
 pose proof (WbRobRetained.prefix _ _ _ _ (S w) Mt ltac:(lia)) as Mw.
 assert (Nw:StqFastTypeQNoA.rv32im s (S w)) by (intros z m B0;apply N;destruct Fin;lia).
 pose proof (proj1 (proj2 Last)) as Fw.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Mw)) as [e Rw].
 pose proof (proj1 (PipelineLoadHeldMmGrant.grant _ _ Rw Fw)) as Rq.
 pose proof (proj1 J) as UV.
 assert (Power:MatchDecodeBus.powered (env(S r))=true).
 { pose proof (proj1 (PipelineLoadHeldMmTimeout.quiet _ _ _ _ _ Mt Held A I (S(S r)) ltac:(lia))) as P0.
   replace (S(S r)-1)%nat with (S r) in P0 by lia. exact P0. }
 assert (Z:flag (fst(s(S r))) 89879=true).
 { destruct (PipelineLoadHeldMmTag.mask _ _ _ _ _ Mr N1 ltac:(lia) F0 J0 Pow V0 Act X) as [Bad|Mark];[exact Bad|].
   exfalso. exact (PipelineLoadHeldMmNoTag.excludes _ _ _ v (S r) Mr N1 ltac:(lia)
     (proj1 (proj2 J)) Power Drop ltac:(intros;apply Alive;lia) Mark). }
 pose proof (delay _ _ _ v (S r) w (DutEdge.previous _ _ _ _ Mw) ltac:(lia) Drop O2 Rq (or_introl Z)) as Dly.
 exists (S r),w. split;[lia|split;[exact B|split;[exact Last|split;[exact Eq|split;[exact Drop|]]]]].
 split;[exact O1|split;[exact O2|split;[exact Z|split;[|exact Dly]]]].
 destruct Dly as (o&y&U&V'&Alloc&Accept).
 pose proof (WbRobRetained.prefix _ _ _ _ (S y) Mw ltac:(lia)) as My.
 assert (Ny:StqFastTypeQNoA.rv32im s (S y)) by (intros z m B0;apply Nw;lia).
 pose proof (PipelineLoadHeldMmGapTime.age _ _ _ _ o _ My Ny ltac:(lia) Rq Alloc Accept) as Age.
 destruct (Nat.eq_dec w (S y)) as [->|];[exfalso;exact (PipelineLoadHeldMmGapTime.gap _ _ _ _ My Ny ltac:(lia) Fw Accept)|lia].
Qed.
Definition remaining:=op<>8195 -> bitSlice x 7 12<>0 ->
 forall k b,ExLoadLast.final s j n k b -> let q:=ExLoadAgIssue.slot (fst(s k)) b in
 forall t,source s k q t -> let p:=(t-2)%nat in let d:=fst(s p) in
 flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 forall v,last s u v -> PipelineLoadHeldMmRestart.restart s u t v q -> flushed u t v q -> let f:=PipelineLoadHeldMmUncFinal.field s v in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488)).
Theorem exact:PipelineLoadHeldMmOlder.remaining env s j <-> remaining.
Proof.
 split;intros C O Z k b Fin q t S0 p d A W u I v V Y G.
 - refine (C O Z k b Fin t S0 A W u I v V Y _).
   destruct G as (a&w&T&B&Last&Eq&Rem&O1&O2&Flush&Time&Delay).
   assert (L0:(u+7<=t)%nat) by lia.
   split;[split;[|left;exact L0]|left;exact L0].
   exists a,w. split;[exact T|split;[exact B|split;[exact Last|split;[exact Eq|split;[exact Rem|]]]]].
   split;[exact O1|split;[exact O2|split;[intros;exact Delay|left;exact Flush]]].
 - exact (C O Z k b Fin t S0 A W u I v V Y (conflict k b t Fin S0 A W u I v V G)).
Qed.
End Report.
End PipelineLoadHeldMmFlush.
