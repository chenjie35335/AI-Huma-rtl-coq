From Huma Require Import HumaDutCsrPathIqLoadResult HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuBack.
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
From Huma Require Import HumaDutPipelineLoadFormat HumaDutPipelineLoadWordPins HumaDutReadZero.
From Huma Require Import HumaDutPipelineLoadHazard HumaDutPipelineStoreResidency
 HumaDutPipelineLoadPhysicalData HumaDutPipelineStoreReport HumaDutStqProtocol.
From Huma Require Import HumaDutPipelineLoadSample HumaDutPipelineLoadFallback HumaDutPipelineLoadTake
 HumaDutPipelineLoadErase HumaDutPipelineLoadSelect HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordBank
 HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect HumaDutPipelineStorePhysical
 HumaDutPipelineLoadDirect HumaDutPipelineLoadSlice HumaDutPipelineLoadGuarded HumaDutPipelineMemoryChecker
 HumaDutPipelineWriteIndex HumaDutPipelineWriteRsMux HumaDutNpcDeepLdIqLsuPriority HumaDutNpcDeepLdIqLsuDirect
 HumaDutExLoadQueue HumaDutLoadCore HumaDutLoadAddress HumaDutExLoadAgHistory HumaDutPipelineLoadPfFinal
 HumaDutStqDataReg HumaDutPipelineWriteDc HumaDutPtwNextRefFault HumaDutWalkNext.
From Huma Require Import HumaDutPipelineLoadNormalCache.
From Huma Require Import HumaDutPipelineLoadNormal HumaDutPipelineLoadChannel
 HumaDutPipelineWriteLaunch HumaDutPipelineWriteDcl HumaDutPipelineWriteDuplicate
 HumaDutPipelineWriteFault HumaDutPipelineWriteRows HumaDutPipelineEpochWinner
 HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuPort HumaDutNpcDeepLdIqLsuHasData
 HumaDutPipelineWriteMixed HumaDutPipelineWriteParkData HumaDutPipelineWriteParkState
 HumaDutPipelineWriteParkHit HumaDutNpcDeepLdWires HumaDutNpcDeepLdState
 HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush HumaDutStq.
From Huma Require Import HumaDutPipelineLoadNormalPort.
From Huma Require Import HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache
 HumaDutPipelineLoadField HumaDutNpcDeepLdArrival HumaDutNpcDeepLdArmed HumaDutNpcDeepLdIqLsuSpan
 HumaDutLdOwnerUpdate HumaDutLdEnable HumaDutPipelineLoadNoTakeDelivery HumaDutPipelineLoadBoundary.
From Huma Require Import HumaDutPipelineLoadOffsetData HumaDutPipelinePulseCheck.
From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutMemAlign HumaDutPipelineLoadExtract.
Module PipelineLoadOffsetHit.
Import PipelineLoadExtract.
Lemma lower w x y:0<=w -> extend w x=extend w y -> bitSlice x 0 w=bitSlice y 0 w.
Proof.
 intros B H. unfold extend in H. apply (f_equal (fun z=>z mod 2^w)) in H.
 cbv beta in H. rewrite !MemAlign.lower in H by lia.
 assert (R:forall z,0<=bitSlice z 0 w<2^w) by (intro z;pose proof (bitSlice_bounds 0 w z) as U;rewrite Z.sub_0_r,Z.max_r in U by lia;exact U).
 rewrite (Z.mod_small _ _ (R x)),(Z.mod_small _ _ (R y)) in H. exact H.
Qed.
Lemma recover op r a b:extract op (lane r a)=extract op (lane r b) ->
 PipelineLoadOffsetData.compatible op r a b.
Proof.
 intro H. right. unfold PipelineLoadOffsetData.piece. unfold extract in H.
 destruct (Z.eqb_spec op 3) as [->|];[apply lower;[lia|exact H]|].
 destruct (Z.eqb_spec op 4099) as [->|];[apply lower;[lia|exact H]|].
 destruct (op=?16387),(op=?20483);exact H.
Qed.
Import PipelineLoadOffsetData PipelineLoadPhysicalData.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Let va:=PipelineLoadEffective.address env s j.
Definition controls k q:=
 let d:=fst(s(Nat.pred k)) in let e:=fst(s k) in
 NpcDeepLdKeep.state e q=9 /\ PipelineLoadNormalPort.isolated d q /\
 (PipelineLoadPaSelect.hit d q=true -> compatible op (raw e q) (word d (LdOwnerRead.ff q 9)) va).
Definition direct:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 controls k (ExLoadAgIssue.slot (fst(s k)) b).
Lemma weaker:PipelineLoadNoTakeDelivery.direct env s j -> direct.
Proof.
 intros D Z k b T. destruct (D Z k b T) as [V [A B]]. split;[exact V|]. split;[exact B|].
 intro H. rewrite A in H. discriminate.
Qed.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads op=true.
Lemma previous p b:ExLoadLast.final s j n (S p) b ->
 let q:=ExLoadAgIssue.slot (fst(s(S p))) b in
 PipelineLoadWordMux.cached (fst(s p)) q=true ->
 ExLoadAgUpdate.stored (fst(s p)) q=LoadHistory.funct3 op.
Proof.
 intros T q C. pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct T;lia)) as M.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as Q.
 destruct (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ T) as (k&c&u&a&G&_&AG&U).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ T G) as [<- <-].
 assert (J:(0<p)%nat) by (destruct AG as [_ [X [Y _]]];lia).
 pose proof (PipelineLoadOffsetData.accepted _ _ _ _ _ M Np J Q C) as No.
 assert (W:ExLoadAgUpdate.stored (fst(s(S p))) q=LoadHistory.funct3 op mod 8).
 { unfold q. rewrite (ExLoadAgHistory.propagated _ _ _ _ _ _ _ M Q AG).
   rewrite (proj2 (ExLoadAgFinal.same_owner _ _ _ _ _ _ _ _ M (proj1 (proj2 T)) AG)) in U.
   unfold op,x,i. rewrite <- U. reflexivity. }
 rewrite (PipelineLoadNormalCache.decoded _ K) in W.
 unfold ExLoadAgUpdate.stored,q in W. rewrite (ExLoadAgUpdate.on_trace _ _ _ _ _ M Q),No in W.
 destruct AG as [A [B [X _]]]. apply LdOwnerHistory.most_recent in A as (_&_&D).
 rewrite (D p ltac:(lia)) in W. unfold ExLoadAgUpdate.stored in W. now rewrite Zmod_mod in W.
Qed.
Definition single k q:=NpcDeepLdKeep.state (fst(s k)) q=9 /\
 PipelineLoadNormalPort.isolated (fst(s(Nat.pred k))) q.
Definition isolated:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 single k (ExLoadAgIssue.slot (fst(s k)) b).
Lemma single_exact k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in single k q ->
 (PipelineLoadBoundary.sample env s j k q <-> controls k q).
Proof.
 intros T q [V B]. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as M.
 destruct k as [|p];[pose proof (proj1 (proj1 (proj2 T))) as X; rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
 cbn [Nat.pred] in B. unfold controls. cbn [Nat.pred].
 destruct (PipelineLoadPaSelect.hit (fst(s p)) q) eqn:A.
 2:{ split;[intro;split;[exact V|split;[exact B|discriminate]]|intro;left].
     exact (PipelineLoadNoTakeDelivery.fresh _ _ _ _ _ _ M (proj1 (proj2 T)) (conj V (conj A B))). }
 pose proof (PipelineLoadNormalPort.ready _ _ _ _ _ M B) as R.
 assert (Eq:PipelineLoadBoundary.sample env s j (S p) q <-> matches env s j (S p) q).
 { unfold PipelineLoadBoundary.sample. cbv zeta. destruct (PipelineLoadBoundary.collision _ _) eqn:D.
 { unfold PipelineLoadBoundary.collision in D. rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in D.
   exfalso. exact (R V (proj2 D)). }
 rewrite (PipelineLoadBoundary.format _ _ _ _ _). split;[|intro H;right;now right].
   intros [(t&U&_&_&_&Hit&_)|[(t&U&_&_&_&_&Hit&_)|H]];[| |exact H];
     injection U as U;subst t;congruence. }
 rewrite Eq.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct T;lia).
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 T)))) as Q.
 destruct (PipelineLoadNormalPort.route _ _ _ _ _ _ M (proj1 (proj2 T)) V B) as (C&l&W&S0&Y&U).
 destruct (PipelineLoadOffsetData.read _ _ _ _ _ M Np Q V C) as [Device Raw].
 pose proof (previous p b T C) as Fn.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g J].
 destruct (PipelineLoadSelect.match_slot _ _ _ J Q (proj1 (andb_prop _ _ C))) as (m&I&Sel&Z).
 destruct (PipelineLoadSelect.unique _ _ l m ltac:(lia) S0 Sel).
 destruct S0 as [[_ [_ [X _]]] _].
 unfold matches. cbv zeta. unfold q in *. rewrite Device,V,Z.eqb_refl.
 rewrite (PipelineLoadNormalCache.head _ _ _ R V U),Raw,Z,(PipelineLoadDirect.value _ _ _ _ _ _ M W K).
 - unfold PipelineLoadDirect.shifted,PipelineLoadDirect.address. rewrite Y,X. split.
   + intro Eq0. split;[reflexivity|split;[exact B|intro;apply recover;exact Eq0]].
   + intros [_ [_ D]]. exact (compatible_value _ _ _ _ (D eq_refl)).
 - unfold PipelineLoadDirect.field,PipelineLoadDirect.address. now rewrite Y,X.
Qed.
Lemma sample k b:ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in controls k q -> PipelineLoadBoundary.sample env s j k q.
Proof.
 intros T q H. exact (proj2 (single_exact k b T (conj (proj1 H) (proj1 (proj2 H)))) H).
Qed.
Theorem transfer:direct -> PipelineLoadBoundary.transfer env s j.
Proof.
 intro D. intro NZ.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&F).
 exists k,b. exact (conj F (sample _ _ F (D NZ k b F))).
Qed.
Theorem supplied:direct -> PipelineLoadBoundary.supplied env s j.
Proof. intro D. right;right. exact (transfer D). Qed.
End Run.
End PipelineLoadOffsetHit.
