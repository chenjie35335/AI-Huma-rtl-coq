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
From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbOwner
 HumaDutNpcDeepLoadTlbPriority HumaDutNpcDeepLoadTlbRecord HumaDutPipelineDelivery
 HumaDutPipelineLoadPaMatch HumaDutPipelineLoadPaWire HumaDutPipelineLoadPaMode
 HumaDutExLoadAgIssue HumaDutPipelineLoadPaAccept HumaDutPipelineLoadEffective HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineLoadWindow HumaDutPipelineLoadField HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadFieldReference HumaDutPipelinePulseFinal HumaDutPipelineLoadPfFinal HumaDutLdEnable
 HumaDutCsrIrq HumaDutExLoadAgFinal HumaDutPipelineLoadExact HumaDutLoadAddress HumaDutLdTrace HumaDutLdStep
 HumaDutExLoadResolve HumaDutExLoadFields.
From Huma Require Import HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaStep HumaDutPipelineLoadNormalCache
 HumaDutPipelineStorePhysical HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutMemAlign HumaDutWalkNext HumaDutPtwNextRefFault HumaDutLoadCore.
From Huma Require Import HumaDutPipelineLoadWordMux HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbSv32
 HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepStaTlbMode HumaDutExLoadMux
 HumaDutStqWrite HumaDutStqDataReg HumaDutPipelineLoadPaSelect HumaDutPipelineLoadPaHistory
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutLdOwnerHistory HumaDutPipelineLoadOffsetData
 HumaDutPipelineLoadMatch HumaDutPipelineLoadPaActual.
Module PipelineLoadPriorOffset.
Import Bus.
Lemma page level v page lo:
 NpcDeepLoadTlbPack.mapPA level v page lo mod 4=v mod 4.
Proof.
 unfold NpcDeepLoadTlbPack.mapPA. change 4 with (2^2).
 destruct level;rewrite <- (StqWrite.cut_zero _ 2 ltac:(lia)) at 1;
 rewrite StqWrite.cut_split by lia.
 all:change (StqWrite.cut v 0 2=v mod 4);apply StqWrite.cut_zero;lia.
Qed.
Lemma inserted init env s k q n a p:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> 0<=q<64 ->
 ExLoadAgHistory.paired s k q n a -> (a<=p<k)%nat -> PipelineLoadPaSelect.hit (fst(s p)) q=true ->
 PipelineLoadPaSelect.addr (fst(s p)) q mod 4=PipelineLoadPaAccept.va (fst(s a)) q mod 4.
Proof.
 intros L N Q G T Hit.
 destruct (ExLoadMux.frame _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d [H U]].
 destruct (PipelineLoadPaWire.at_port _ _ _ H Q Hit) as (l&[B [Z _]]&V&D).
 pose proof (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ L N Q G T B Z) as Eq.
 rewrite D,(PipelineLoadPaMode.physical _ _ H _ B V).
 unfold PipelineLoadPaMode.selected. destruct (StqStaMode.direct (fst(s p))) eqn:F;[now rewrite Eq|].
 set (u:=(l-14)%nat). assert (Bound:(u<4)%nat) by (unfold u;lia).
 assert (Id:l=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in V,Eq|-*.
 assert (M:NpcDeepStaTlbMode.direct (fst(s p))=false) by (rewrite NpcDeepLoadTlbSv32.mode;exact F).
 fold (NpcDeepLoadTlbLane.addr (fst(s p)) (NpcDeepLoadTlbLane.path_at u)).
 rewrite (proj2(proj2(proj2(NpcDeepLoadTlbReply.accepted _ _ _ H U Bound V M)))).
 pose proof (NpcDeepLoadTlbSv32.computed _ _ _ _ H U Bound V Eq) as C. rewrite M in C. rewrite C.
 unfold NpcDeepLoadTlbSv32.translate. rewrite F. match goal with |- (if ?b then _ else _) mod _ = _ => destruct b end;apply page.
Qed.
Definition empty d q:=word d (LdOwnerRead.ff q 8) mod 2=?0.
Lemma previous init env s p q n a:
 DutTrace.legal init env s (S p) -> StqFastTypeQNoA.rv32im s (S p) -> 0<=q<64 ->
 ExLoadAgHistory.paired s (S p) q n a -> PipelineLoadWordMux.cached (fst(s p)) q=true ->
 word (fst(s p)) (LdOwnerRead.ff q 9) mod 4 =
 if empty (fst(s p)) q then 0 else PipelineLoadPaVa.current (fst(s(S p))) q mod 4.
Proof.
 intros L N Q G C.
 rewrite (PipelineLoadPaVa.retained _ _ _ _ _ _ _ L Q G).
 pose proof G as [Alloc [Age [T [Acc No]]]].
 pose proof (PipelineLoadOffsetData.accepted _ _ _ _ _ L N ltac:(lia) Q C) as U.
 assert (P:(a<p)%nat) by (destruct (Nat.eq_dec a p) as [->|];[congruence|lia]).
 assert (Prev:ExLoadAgHistory.paired s p q n a).
 { split.
   - apply LdOwnerHistory.most_recent. apply LdOwnerHistory.most_recent in Alloc as [_ [B D]].
     split;[lia|]. split;[exact B|]. intros r R. apply D;lia.
   - split;[exact Age|]. split;[exact P|]. split;[exact Acc|]. intros r R. apply No;lia. }
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ J Q Prev) as [[X _]|(u&[Y [H _]]&X)];
   pose proof (f_equal (@fst Z Z) X) as En;pose proof (f_equal (@snd Z Z) X) as Value;unfold PipelineLoadPaStep.result in En,Value;cbn [fst snd] in En,Value;unfold empty;rewrite En;
   rewrite <- (PipelineLoadNormalCache.low (word (fst(s p)) (LdOwnerRead.ff q 9))),Value.
 - reflexivity.
 - exact (inserted _ _ _ _ _ _ _ _ J ltac:(intros r m D;apply (StqFastTypeQNoA.plain _ _ _ _ L N);lia) Q Prev Y H).
Qed.
End PipelineLoadPriorOffset.
