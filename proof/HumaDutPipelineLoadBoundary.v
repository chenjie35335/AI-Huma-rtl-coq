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
From Huma Require Import HumaDutPipelineStoreChecker HumaDutPipelineSv32Load HumaDutPipelineFetchReport
 HumaDutPipelineWalk HumaDutPipelineDirect HumaDutPtwNextLineRecords HumaDutFaultData
 HumaDutKnownMismatch HumaDutCsrPathExact HumaDutPipelineLoadGuarded HumaDutPipelineLoadWordMux.
From Huma Require Import HumaDutPipelineMemoryChecker HumaDutPipelineEpochScan.
From Huma Require Import HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineWakeFind
 HumaDutPipelineEpochService HumaDutPipelineLoadEqual HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutPipelineStoreBoth HumaDutPipelineLoadWindow.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutPipelineLoadPfFinal
 HumaDutWbRobNonzero.
From Huma Require Import HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutPipelinePulseLoad HumaDutPrf HumaDutWbRobCommit HumaDutPipelineLoadHeld HumaDutStateNextProducer HumaDutNpcDeepLdIqLsuStable HumaDutArbReplay HumaDutArbResults HumaDutStqFastHistory.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineTranslated HumaDutPipelineRetirement HumaDutPipelineConsumer HumaDutPipelineSv32Load HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineLoadNormalSingle HumaDutPipelinePeripheral.
Module PipelineLoadBoundary.
(* The physical write bus combines all matching ports by bitwise OR. Only
   strictly later writes need exclusion, so simultaneous responses may differ. *)
Import WbRobRetained.
Definition merged st a:=fold_right Z.lor 0 (ArbResults.results st a).
Lemma last s p v h z :
 (p<h)%nat -> StqFastHistory.active s p h ->
 In z (ArbResults.results (fst(s p)) v) ->
 (forall u y,(p<u<h)%nat -> ~In y (ArbResults.results (fst(s u)) v)) ->
 ArbReplay.replay s v h=merged (fst(s p)) v.
Proof.
 induction h as [|h IH];intros T A I U;[lia|].
 cbn [ArbReplay.replay]. unfold ArbReplay.advance. rewrite (A (S h) ltac:(lia)).
 destruct (Nat.eq_dec p h) as [->|D].
 - unfold merged. destruct (ArbResults.results (fst(s h)) v);[contradiction|reflexivity].
 - destruct (ArbResults.results (fst(s h)) v) as [|x xs] eqn:W.
   + apply IH;[lia|intros n Q;apply A;lia|exact I|intros n y Q;apply U;lia].
   + exfalso. apply (U h x ltac:(lia));rewrite W;now left.
Qed.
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

Let n:=RobPhysical.index old i.
Let a:=Prf.preg old i.
Variables (k:nat) (b:ExLoadTree.payload).
Hypothesis T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Let data:=fst(s k).
Let q:=ExLoadAgIssue.slot data b.
Hypothesis S0:PipelineLoadReport.safe env s j.
Hypothesis NZ:bitSlice x 7 12<>0.
Theorem read:ExLoadReplay.read s j i=merged data a.
Proof.
 destruct (PipelineLoadIssued.issued _ _ _ _ L E N0 F I K k b T S0 NZ) as [z M].

 destruct (PipelineLoadIssued.available _ _ _ _ L E N0 F I K k b T S0 NZ) as (_&_&_&_&A).
 destruct (PipelineLoadReplay.after _ _ _ _ L E N0 F I K k b T) as (Time&U&R&Done).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I0&V&_).
 pose proof (eq_sym (WbRobRetained.slot_tag _ _ i H V I0)) as Z0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 unfold ExLoadReplay.read.
 change ((if a=?0 then 0 else ExLoadReplay.replay s a j)=merged data a).
 rewrite (proj2 (Z.eqb_neq a 0) A),<-(ExLoadReplay.replace_replay _ _ _ _ _ P).
 refine (last s k a j z (proj2 Time) _ _ _).
 - intros p B. destruct (Nat.eq_dec p j) as [->|Ne].
   + exact (WbRobCommit.running _ _ _ _ P (proj1(proj2 E))).
   + exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ p L ltac:(lia)) (proj1 (R p ltac:(lia)))).
 - rewrite (ExLoadReplay.replace_results _ _ _ _ _ (prefix _ _ _ _ k L ltac:(lia))).
   exact (NpcDeepLdIqLsuStable.present _ _ _ _ M).
 - intros p y B G. destruct (StateNextProducer.origin _ _ _ _ a y (prefix _ _ _ _ p L ltac:(lia)) A G) as [m Y].
   destruct (PipelineLoadHeld.single _ _ _ _ k n a z L NA Time A Z0 M U R Done p m y ltac:(lia) Y) as [-> [-> _]].
   lia.
Qed.
End Report.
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

Let op:=LoadHistory.key x.
Let va:=PipelineLoadEffective.address env s j.
Definition collision d q:=(NpcDeepLdKeep.state d q=?9) && PipelinePulseCheck.conflict d q.
Lemma clear d q:collision d q=false -> PipelineLoadFormat.boundary d q.
Proof.
 intros H V G. unfold collision in H. rewrite V,Z.eqb_refl,(proj2 (PipelinePulseCheck.conflict_spec _ _) G) in H. discriminate.
Qed.
(* Keep the original local data test unless different responses target the
   same issued queue entry. In that case check the actual merged data. *)
Definition formatted k q:=
 let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then PipelinePeripheral.valid op (word d 268370)
 else PipelineLoadPhysicalData.matches env s j k q.
Lemma format k q:formatted k q <-> PipelineLoadPhysicalData.matches env s j k q.
Proof.
 unfold formatted;cbv zeta. destruct (PipelineLoadWordMux.device _ _) eqn:B;[|reflexivity].
 unfold PipelineLoadPhysicalData.matches;cbv zeta. rewrite B. symmetry. apply PipelinePeripheral.exact.
Qed.
Definition sample k q:=
 PipelineLoadNormalSingle.fresh s k q \/
 let d:=fst(s k) in
 if collision d q then merged d (Prf.preg old i)=
    PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw d q) va)
 else PipelineLoadNormal.normal s k q \/ formatted k q.
Definition transfer:=bitSlice x 7 12<>0 -> exists k b,
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\ sample k (ExLoadAgIssue.slot (fst(s k)) b).
Definition supplied:=bitSlice x 7 12=0 \/ PipelineMemoryChecker.device_word env s j \/ transfer.
Lemma legacy:PipelineMemoryChecker.supplied env s j -> supplied.
Proof.
 intros [Z|[D|U]];[left;exact Z|right;left;exact D|right;right].
 intro NZ. destruct (U NZ) as (k&b&T&B&M).
 exists k,b. split;[exact T|].
 right. cbv zeta. destruct (collision _ _) eqn:C;[|right;now apply format].
 unfold collision in C. rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in C.
 exfalso. exact (B (proj1 C) (proj2 C)).
Qed.
Lemma payload (Safe:PipelineLoadReport.safe env s j) (A:PipelineLoadWindow.inputs env s j):
 supplied -> PipelineLoadWrite.value env s j.
Proof.
 intros [Z|[D|U]].
 - exact (PipelinePulseLoad.payload _ _ _ _ L E N0 F I K Safe A (or_introl Z)).
 - exact (PipelinePulseLoad.payload _ _ _ _ L E N0 F I K Safe A (or_intror (or_introl D))).
 - { destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&T).
 apply (proj2 (PipelineLoadWord.replay _ _ _ _ L E N F I K Safe k b T)).
 intro NZ. destruct (U NZ) as (p&c&G&M).
 destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T G) as [<- <-].
 unfold sample in M;cbv zeta in M.
 destruct M as [Fresh|M].
 { destruct (PipelineLoadNormalSingle.single _ _ _ _ L E N0 F I K A Safe _ _ T Fresh) as [B Y].
   exact (eq_trans (PipelineLoadReply.read _ _ _ _ L E N0 F I K k b T Safe NZ
     (PipelineLoadFormat.localize _ _ _ _ L E N0 F I K Safe k b T NZ B))
     (PipelinePulseLoad.observed_word _ _ _ _ L E N0 F I K Safe A k b T Y)). }
 destruct (collision _ _) eqn:C.
 - rewrite (read _ _ _ _ L E N0 F I K k b T Safe NZ).
   pose proof (prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [r H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
   unfold PipelineLoadWord.decoded. rewrite (PipelineLoadWordMux.select _ _ _ H B).
   destruct (PipelineLoadWordMux.device _ _) eqn:D.
   + pose proof (PipelineLoadDevicePort.active _ _ _ H B D) as St.
     unfold collision in C. rewrite andb_true_iff,Z.eqb_eq in C. lia.
   + unfold PipelineLoadPhysicalData.raw in M;cbv zeta in M.
     destruct (PipelineLoadWordMux.cached _ _);exact M.
 - assert (Y:PipelineLoadPhysicalData.matches env s j k (ExLoadAgIssue.slot (fst(s k)) b)).
   { destruct M as [P|P];[|now apply format].
     exact (PipelineLoadNormal.matches _ _ _ _ L E N0 F I K A Safe k b T (clear _ _ C) P). }
   exact (eq_trans (PipelineLoadReply.read _ _ _ _ L E N0 F I K k b T Safe NZ
    (PipelineLoadFormat.localize _ _ _ _ L E N0 F I K Safe k b T NZ (clear _ _ C)))
   (PipelinePulseLoad.observed_word _ _ _ _ L E N0 F I K Safe A k b T Y)). }
Qed.
Theorem direct : PipelineDirect.direct old -> StqStaMode.direct old=true ->
 FaultData.aligned st -> ~KnownMismatch.seip env s j i ->
 supplied ->
 PhysicalChecker.checked st \/ PipelinePulseFinal.witness env s j.
Proof.
 intros D M A Z U. destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [X|X];[now right|left].
 apply (proj2 (PipelineLoadChecker.checker _ _ _ _ L E N F I K
   (fun R=>let W:=PipelinePulseRetire.supplied _ _ _ _ L E N0 F I K M X in
     conj (PipelineLoadWindow.origin _ _ _ _ L E N0 F I K (proj1 R) W)
       (conj (payload (proj1 R) W U)
        (match D with
         | or_introl B=>PipelineWalk.bypass _ _ _ _ L E N B
         | or_intror B=>PipelineWalk.machine _ _ _ _ L E N B (fun _=>M)
         end))))).
 exact (proj2 (PipelineMemoryChecker.direct_ready env s j D M) (conj A Z)).
Qed.
Definition address_mode:=(PipelineDirect.direct old /\ StqStaMode.direct old=true) \/
 (PipelineWalk.request env s j i x /\ PipelineSv32Load.permit old i=true).
Definition operation:=LoadHistory.loads (LoadHistory.key x)=true /\ address_mode /\
 (FaultData.aligned st -> supplied).
Lemma classify:address_mode -> ~PipelineRetirement.mismatch env s j ->
 (FaultData.aligned st -> supplied) ->
 PhysicalChecker.checked st \/ (PipelineRetirement.independent env s j=false /\
 (PipelineConsumer.stale env s j \/ PipelineConsumer.wrap env s j)).
Proof.
 intros D G U.
 destruct (PipelineTranslated.exclusions env s j init L E F I G) as [Z [_ A]].
 specialize (A (or_intror K)).
 enough (B:PhysicalChecker.checked st \/ PipelinePulseFinal.witness env s j).
 { destruct B as [Y|Y];[now left|right]. split;[|exact (PipelineConsumer.load _ _ _ K Y)].
   destruct Y as (k&b&h&a&m&l&_&V&_).
   unfold PipelineRetirement.independent;cbv zeta. fold i x.
   rewrite (StqFastTypeStore.load_opcode _ K).
   change ((bitSlice x 15 20 =? 0)=false). apply Z.eqb_neq. intro R. apply V.
   unfold AddMove.version. fold i x. rewrite R. reflexivity. }
 destruct D as [[D M]|[W P]].
 - exact (direct D M A Z (U A)).
 - destruct (PipelinePulseLoad.decide _ _ _ _ L E N0 F I K) as [X|X];[now right|left].
   assert (S0:PipelineLoadReport.safe env s j) by
    exact (conj (PipelineTranslated.accepts env s j init L E N0 F I W) (conj A P)).
   pose proof (PipelinePulseRetire.supplied_all _ _ _ _ L E N0 F I K S0 X) as Q.
   apply (proj2 (PipelineLoadChecker.checker _ _ _ _ L E N F I K
    (fun _=>conj (PipelineLoadWindow.origin _ _ _ _ L E N0 F I K S0 Q)
     (conj (payload S0 Q (U A)) (PipelineWalk.memory _ _ _ _ L E N W))))).
   exact (conj S0 (proj2 (KnownMismatch.seip_iff env s j i) Z)).
Qed.
End Report.
End PipelineLoadBoundary.
