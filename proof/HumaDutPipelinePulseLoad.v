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
Module PipelinePulseLoad.
Import PipelinePulseFinal PipelinePulseCheck PipelinePulseEvidence PipelineLoadFormat.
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
Let base:=snd (AddMove.version old j i x).
Lemma decide:PipelinePulseFinal.witness env s j \/ PipelinePulseRetire.load_checks env s j.
Proof.
 destruct (PipelinePulseFinal.actual _ _ _ _ L E N0 F I K) as (k&b&h&a&m&l&R).
 enough (Z:(base<>0 /\ hit env s h base (Nat.pred a)) \/ ~load_fault env s j).
 { destruct Z as [A|A];[left;exists k,b,h,a,m,l;auto|right].
   exact (proj1 (loads init env s j L N0) A). }
 rewrite (one env s j _ _ _ _ _ _ R).
 destruct (Z.eq_dec base 0) as [B|B];[right;tauto|].
 destruct R as [[T _] [[_ [_ [A _]]] _]].
 destruct (check s h base (Nat.pred a)) eqn:X.
 - right. intros [_ H]. exact (proj1 (version init env s j L N0 h base (Nat.pred a) ltac:(lia)) X H).
 - left. split;[assumption|exact (locate init env s j L N0 h base (Nat.pred a) ltac:(lia) X)].
Qed.
Lemma observed_word (Safe:PipelineLoadReport.safe env s j) (A:PipelineLoadWindow.inputs env s j)
 k b (T:ExLoadLast.final s j (ExLoadRetire.robno old i) k b):
 let d:=fst(s k) in let q:=ExLoadAgIssue.slot d b in
 PipelineLoadPhysicalData.matches env s j k q ->
 PipelineLoadReply.payload d q=PipelineLoadWord.decoded env s j k q.
Proof.
 intros d q M. unfold PipelineLoadPhysicalData.matches in M. cbv zeta in M. fold d q op va in M.
 unfold PipelineLoadWord.decoded. fold i x op va.
 unfold q,d. rewrite (PipelineLoadFormat.source _ _ _ _ L k b T). unfold selected.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [r H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
 fold d q. destruct (PipelineLoadWordMux.device d q) eqn:G.
 - assert (R:PipelineLoadAgRoute.prerequisites env s j) by
     exact (PipelineLoadOperand.reduce _ _ _ _ L E N0 F I K (PipelineLoadReturned.reduce _ _ _ _ L N0
       (PipelineLoadWindow.discharge _ _ _ _ L E N0 F I K A))).
   destruct (PipelineLoadAgRoute.route _ _ _ _ L E N F I K Safe R) as (p&c&n&a&U&J&_&_&V&_).
   destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T U) as [<- <-].
   pose proof (eq_trans (PipelineLoadPaVa.retained _ _ _ _ _ _ _ P B J) V) as Addr.
   unfold q,d in *. rewrite (PipelineLoadDevice.device _ _ _ H B G).
   assert (Y:PipelineLoadRealign.position (word (fst(s k)) 268370) (word (fst(s k)) (LdOwnerRead.ff (ExLoadAgIssue.slot (fst(s k)) b) 21))=
     PipelineLoadRealign.position (word (fst(s k)) 268370) va).
   { unfold PipelineLoadRealign.position,PipelineLoadRealign.off,va. rewrite <-Addr. unfold PipelineLoadPaVa.current.
     rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 1073741824;reflexivity). reflexivity. }
   rewrite Y. unfold op,va,x,i. rewrite (PipelineLoadForward.aligned _ _ _ _ L E N F I K Safe).
   rewrite Z.mod_small by exact (proj1 (PhysicalPc.get r _ H 268370 32 871 1107 ltac:(vm_compute;auto))).
   exact M.
 - unfold PipelineLoadPhysicalData.raw in M. cbv zeta in M.
   unfold q,d in *. rewrite (PipelineLoadWordMux.select _ _ _ H B),G.
   destruct (PipelineLoadWordMux.cached _ _);exact M.
Qed.
Lemma payload (Safe:PipelineLoadReport.safe env s j) (A:PipelineLoadWindow.inputs env s j):
 PipelineMemoryChecker.supplied env s j -> PipelineLoadWrite.value env s j.
Proof.
 intros D. assert (V:PipelineLoadPhysicalData.transfer env s j).
 { intro NZ. destruct D as [Z|[[Op M]|Y]].
   - contradiction.
   - destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&T).
     specialize (M k b T). unfold PipelineMemoryChecker.device in M.
     exists k,b. split;[exact T|]. cbv zeta. split.
     + pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(pose proof(proj1 T);lia)) as P.
       destruct (Frame.at_edge _ _ _ _ P) as [r H].
       pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
       pose proof (PipelineLoadDevicePort.active _ _ _ H B M) as St.
       intro G. congruence.
     + unfold PipelineLoadPhysicalData.matches. cbv zeta. rewrite M,Op. reflexivity.
   - exact (Y NZ). }
 destruct (PipelineLoadPfFinal.complete _ _ _ _ L E N F I K) as (k&b&T).
 apply (proj2 (PipelineLoadWord.replay _ _ _ _ L E N F I K Safe k b T)).
 intro NZ. destruct (V NZ) as (p&c&U&B&M).
 destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ T U) as [<- <-].
 exact (eq_trans (PipelineLoadReply.read _ _ _ _ L E N0 F I K k b T Safe NZ
    (PipelineLoadFormat.localize _ _ _ _ L E N0 F I K Safe k b T NZ B))
   (observed_word Safe A k b T M)).
Qed.
Theorem direct : PipelineDirect.direct old -> StqStaMode.direct old=true ->
 FaultData.aligned st -> ~KnownMismatch.seip env s j i ->
 PipelineMemoryChecker.supplied env s j ->
 PhysicalChecker.checked st \/ PipelinePulseFinal.witness env s j.
Proof.
 intros D M A Z U. destruct decide as [X|X];[now right|left].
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
End Report.
End PipelinePulseLoad.
