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
From Huma Require Import HumaDutPipelineLoadBoundary HumaDutPipelineLoadFlushReply
 HumaDutPipelineLoadFlushData HumaDutPipelineLoadFieldMapped HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineLoadOffsetHit HumaDutPipelineLoadField HumaDutPipelineLoadMatch
 HumaDutPipelineLoadNormalCache HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaStep
 HumaDutPipelineLoadOffsetData HumaDutPipelineStorePhysical HumaDutPipelineLoadFieldReference
 HumaDutPipelineLoadEffective HumaDutExLoadAgFinal HumaDutExLoadAgHistory HumaDutLdOwnerHistory
 HumaDutExLoadFields HumaDutExLoadResolve HumaDutPipelineLoadExact HumaDutPipelineLoadFlushValue
 HumaDutPipelineLoadNormal HumaDutLdOwnerRead HumaDutExLoadAgUpdate HumaDutPipelineLoadPaSelect
 HumaDutPipelineLoadDevice HumaDutPipelineLoadRealign HumaDutPipelineLoadExtract HumaDutPipelineLoadReply
 HumaDutPipelineLoadWordBank HumaDutLoadAddress HumaDutEdge HumaDutBus.
From Huma Require Import HumaDutPipelineLoadDeliveryExact HumaDutPipelineFiltered.
From Huma Require Import HumaDutPipelineDeviceOffsets.
From Huma Require Import HumaDutPipelineAccess HumaDutPipelineDataEffective HumaDutPipelineWalkRequest
 HumaDutPipelineIrqAdmits HumaDutIrqExact.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadField.
From Huma Require Import HumaDutPipelineLoadNormal.
From Huma Require Import HumaDutPipelineLoadSelect HumaDutPipelineLoadDirect
 HumaDutPipelineLoadNoTake HumaDutPipelineLoadNoTakeCache HumaDutNpcDeepLdIqLsuPriority.
From Huma Require Import HumaDutPipelineLoadBits.
From Huma Require Import HumaDutPipelineLoadNormalPort HumaDutPipelineLoadMatch.
From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineL1Unique
 HumaDutPipelineLoadPaWire HumaDutPipelineAgState HumaDutPipelineRpUnique
 HumaDutNpcDeepLdIqRpResident HumaDutNpcDeepLdIqRpLive HumaDutNpcDeepLdKeep.
From Huma Require Import HumaDutPipelineLoadLaunchSet HumaDutNpcDeepLdIqLsuHasData HumaDutExLoadQueue.
From Huma Require Import HumaDutPipelineEpochWinner HumaDutPipelineWriteRows HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineLoadFlushIssued HumaDutNpcDeepLdWindow
 HumaDutPipelineLoadPending HumaDutPipelineLoadUnique HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineWriteMixed HumaDutPipelineWritePriority
 HumaDutPipelineWriteWinner HumaDutPipelineWriteEvidence HumaDutPipelineOverlap
 HumaDutPipelineWriteMux HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuPairs.
Module PipelineLoadFinalSample.
From Huma Require Import HumaDutPipelineLoadRawPins HumaDutPipelineWriteLaunch HumaDutPipelineWriteDuplicate.
From Huma Require Import HumaDutPipelineLoadTake HumaDutPipelineLoadShifted
 HumaDutPipelineLoadExpand HumaDutPipelineLoadExpandPins HumaDutCapture HumaDutExLoadMux
 HumaDutExLoadResponse HumaDutPc HumaDutPipelineLoadExtend HumaDutLoadCore.
Module Forward.
Import Bus ReadZero LoadLogic PipelineLoadDirect PipelineLoadShifted PipelineLoadExpandPins.
Lemma small w z: (w=8 \/ w=16) -> 0<=z<128 ->
 bitSlice z 0 w=z /\ PipelineLoadExtract.extend w z=z.
Proof.
 intros W Z0.
 assert (R:0<=z<2^w) by (destruct W as [->| ->];cbn;lia).
 assert (B:bitSlice z 0 w=z).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r,Z.sub_0_r. now apply Z.mod_small. }
 assert (C:bitSlice z (w-1) w=0).
 { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_small by (destruct W as [->| ->];cbn;lia).
   apply Z.mod_0_l. apply Z.pow_nonzero;lia. }
 split;[exact B|]. unfold PipelineLoadExtract.extend,PipelineLoadExtract.high,LoadLogic.parts.
 rewrite B,C. change ((0=?1)) with false. cbn beta iota.
 rewrite Z.mod_0_l by (apply Z.pow_nonzero;lia). rewrite Z.shiftl_0_l,Z.lor_0_l. now apply Z.mod_small.
Qed.
Lemma if_same (c:bool) (x:Z):(if c then x else x)=x. Proof. destruct c;reflexivity. Qed.
Lemma same v u z code:0<=z<128 ->
 evaluate v u z=PipelineLoadExtract.extract code z.
Proof.
 intro R. destruct (small 8 z ltac:(auto) R) as [A B]. destruct (small 16 z ltac:(auto) R) as [C D].
 unfold evaluate,PipelineLoadExtend.cast,PipelineLoadExtract.extract. cbv zeta.
 destruct u;cbn beta iota;rewrite A,B,C,D;repeat match goal with |- context [if ?c then z else z] => rewrite (if_same c z) end;reflexivity.
Qed.
Definition predict st i :=
 let f:=forward i in
 evaluate (pick st 2 (low f)) (pick st 1 (high f)=?1) (word st (id (arg f))).
Lemma value init env s p i:
 DutTrace.legal init env s (S p) -> (14<=i<18)%nat ->
 let st:=fst(s p) in chosen st i=true ->
 PipelineLoadEqual.payload (fst(s(S p))) (lane i)=predict st i.
Proof.
 intros L I st Y.
 destruct (cert _ I) as (_&W&O&C&Cap&D&Latch).
 destruct (PipelineLoadExpand.ports i I) as [A B].
 pose proof A as (_&_&_&_&_&_&_&_&Z1). pose proof B as (_&_&_&_&_&_&_&_&Z2).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [g [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ Latch) as Q.
 change (PipelineLoadEqual.payload (fst(s(S p))) (lane i)=word st (id (intermediate i))) in Q.
 rewrite Q. unfold st. rewrite (ExLoadResponse.conditional _ _ G _ 32 _ _ _ _ _ _ ltac:(lia) D (tap_bit _ _ G _ _ _ C)
   (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ Z1)) (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ Z2))).
 destruct (ExLoadMux.frame _ _ _ _ P) as [d [H R]].
 unfold shifted,field,address in *. fold st. fold (chosen st i).
 rewrite Y.
 exact (PipelineLoadShifted.issued _ _ H R _ A).
Qed.
End Forward.
Import PipelineLoadBoundary PipelineLoadNormalCache Bus.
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
Hypothesis Tr:LdEnable.trap old=false.

Definition loading:=LoadHistory.loads (LoadHistory.key x)=true.
Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Let n:=ExLoadRetire.robno old i.
Definition sample_at k q:=
 let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then
   PipelineDeviceOffsets.accepts op (word d 268370) (word d (LdOwnerRead.ff q 21) mod 4) (va mod 4)
 else PipelineLoadBoundary.sample env s j k q.
Definition returned:=bitSlice x 7 12<>0 -> forall k b, ExLoadLast.final s j n k b ->
 sample_at k (ExLoadAgIssue.slot (fst(s k)) b).
Definition delivery:=loading -> returned.
Lemma sample_exact k b:loading -> ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadDeliveryExact.sample_at env s j k q <-> sample_at k q).
Proof.
 intros K F q. unfold PipelineLoadDeliveryExact.sample_at,sample_at;cbv zeta.
 destruct (PipelineLoadWordMux.device _ _);[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct F;lia))) as [d H].
 exact (PipelineDeviceOffsets.exact _ _ _ _ K (proj1 (PhysicalPc.get _ _ H 268370 32 871 1107 ltac:(vm_compute;auto)))).
Qed.
Lemma exact:loading -> (PipelineLoadDeliveryExact.delivered env s j <-> returned).
Proof.
 intro K. split.
 - intros D X k b F. destruct (D X) as (r&c&G&H).
   destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ F G) as [<- <-]. exact (proj1 (sample_exact _ _ K F) H).
 - intros R X. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr
    (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
   exists k,b. exact (conj T (proj2 (sample_exact _ _ K T) (R X k b T))).
Qed.
Lemma all:PipelineFiltered.delivery env s j <-> delivery.
Proof. split;intros H K;[exact (proj1 (exact K) (H K))|exact (proj2 (exact K) (H K))]. Qed.
Definition device z a:=
 if a=?va mod 4 then PipelinePeripheral.valid op z
 else z=0 \/ (a<va mod 4 /\ (op=3 \/ op=4099) /\ z=4294967295).
Definition observed_sample k q:=
 let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then device (word d 268370) (word d (LdOwnerRead.ff q 21) mod 4)
 else PipelineLoadBoundary.sample env s j k q.
Definition observed_return:=bitSlice x 7 12<>0 -> forall k b, ExLoadLast.final s j n k b ->
 observed_sample k (ExLoadAgIssue.slot (fst(s k)) b).
Definition observed_delivery:=loading -> observed_return.
Lemma quiet:PipelineLoadOffsetHit.direct env s j -> loading -> observed_return.
Proof.
 intros D K NZ k b T. unfold observed_sample;cbv zeta.
 specialize (D NZ k b T).
 destruct (PipelineLoadWordMux.device _ _) eqn:G.
 - pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [r H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 T)))) as B.
   pose proof (PipelineLoadDevicePort.active _ _ _ H B G). destruct D as [V _]. congruence.
 - exact (PipelineLoadOffsetHit.sample _ _ _ _ L E N Tr K k b T D).
Qed.
Definition aligned_sample k q:=
 let d:=fst(s k) in
 if collision d q then merged d (Prf.preg old i)=
    PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw d q) va)
 else PipelineLoadNormal.normal s k q \/ formatted env s j k q.
Lemma compact k b (Fin:ExLoadLast.final s j n k b):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadBoundary.sample env s j k q <-> aligned_sample k q).
Proof.
 intro q. split;[intros [Fresh|V]|intro V;now right];[|exact V].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as P.
 destruct (PipelineLoadNormalSingle.normal _ _ _ _ _ _ P (proj1 (proj2 Fin)) Fresh) as [Bound Normal].
 unfold aligned_sample. cbv zeta. destruct (collision _ _) eqn:C;[|now left].
 unfold collision in C. apply andb_true_iff in C as [State Diff].
 exfalso. exact (Bound (proj1 (Z.eqb_eq _ _) State) (proj1 (PipelinePulseCheck.conflict_spec _ _) Diff)).
Qed.
Lemma device_only k b (Fin:ExLoadLast.final s j n k b):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadWordMux.device (fst(s k)) q=true ->
 (aligned_sample k q <-> PipelinePeripheral.valid op (word (fst(s k)) 268370)).
Proof.
 intros q D.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1(proj2 Fin)))) as B.
 pose proof (PipelineLoadDevicePort.active _ _ _ H B D) as State. fold q in State.
 assert (NotNormal:~PipelineLoadNormal.normal s k q).
 { intros (u&Eq&Path). destruct Path as [S0 _]. subst k. congruence. }
 unfold aligned_sample,collision,formatted. cbv zeta. rewrite State,D.
 change (PipelineLoadNormal.normal s k q \/ PipelinePeripheral.valid op (word (fst(s k)) 268370) <-> PipelinePeripheral.valid op (word (fst(s k)) 268370)).
 tauto.
Qed.
(* The winner can be used even when other lanes carry the same payload. *)
Definition cache_route k q:=
 let d:=fst(s(Nat.pred k)) in let e:=fst(s k) in
 NpcDeepLdKeep.state e q=9 /\ PipelineLoadWordMux.cached d q=true /\
 exists l,(14<=l<18)%nat /\ PipelineLoadSelect.selected d q l /\
 PipelineLoadDirect.chosen d l=false /\
 In (PipelineLoadDirect.lane l) (NpcDeepLdIqLsuPriority.inputs e q).
Lemma fits_arb (A:CsrIrq.arbitration old st):loading -> (LoadHistory.bits op+8*(va mod 4)<=?32)=true.
Proof.
 intro K. pose proof (proj1 (PipelineIrqAdmits.exact _)
    (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A))) as M.
 pose proof (proj1 (proj2 (proj1 (PipelineAccess.load _ _ _ _ L E N0 Tr M K) A))) as D.
 unfold PipelineAccess.aligned,PipelineDataEffective.address in D;cbv zeta in D.
 fold old i x op in D. change (LoadHistory.loads op=true) in K. rewrite K in D.
 change ((PipelineWalkRequest.width op=32 -> va mod 4=0) /\
         (PipelineWalkRequest.width op=16 -> va mod 2=0)) in D.
 apply Z.leb_le. pose proof (Z.mod_pos_bound va 4 ltac:(lia)).
 pose proof (Z.div_mod va 4 ltac:(lia)). pose proof (Z.div_mod va 2 ltac:(lia)).
 unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K. clearbody op.
 destruct K as [<-|[<-|[<-|[<-| <-]]]];
 unfold PipelineWalkRequest.width,LoadHistory.bits in *;cbn [Z.eqb Pos.eqb] in D |- *;lia.
Qed.
(* A fresh AGU target is in state 1. A replay target is in state 2
   without a registered L2 request. Neither can accept a cache response. *)
Lemma exclusive p q:DutTrace.legal init env s (S p) ->
 StqFastTypeQNoA.rv32im s (S p) -> (0<p)%nat -> 0<=q<64 ->
 PipelineLoadWordMux.cached (fst(s p)) q=true ->
 PipelineLoadPaSelect.hit (fst(s p)) q=false.
Proof.
 intros M Range Pos Q C.
 destruct (PipelineLoadPaSelect.hit _ _) eqn:Hit;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ M) as Prev.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ M Range) as NA.
 destruct (Frame.at_edge _ _ _ _ Prev) as [d H].
 destruct (PipelineLoadPaWire.at_port _ _ _ H Q Hit) as (l&[I [T _]]&_).
 destruct (PipelineLoadPaSource.source _ _ _ _ H I T) as (u&U&Active&_&Row&_).
 destruct (lt_dec u 4) as [G|G].
 - destruct (PipelineL1Unique.agu _ _ G Active) as [Ag Eq].
   pose proof (PipelineAgState.fresh _ _ _ _ _ M NA Pos G Ag) as Fresh.
   pose proof (PipelineLoadNoTakeCache.source _ _ _ H Q C) as State.
   rewrite Row,Eq in State. lia.
 - destruct (PipelineL1Unique.rp _ u ltac:(lia) Active) as [Rp Eq].
   pose proof (proj1 (PipelineRpUnique.replay _ _ (u-4)%nat H ltac:(lia) Rp)) as Res.
   pose proof (proj1 (NpcDeepLdIqRpResident.maintained _ _ _ _ Prev
       ltac:(intros a b B;apply NA;lia) Pos) (u-4)%nat ltac:(lia) Res) as Live.
   change (NpcDeepLdIqRpLive.live (fst(s p)) (PipelineL1Unique.at_rp (fst(s p)) (u-4)%nat)) in Live.
   rewrite <-Eq,<-Row in Live. destruct Live as [_ [State Vacant]].
   rewrite (proj2 (PipelineLoadNoTakeCache.quiet_or_vacant _ _ _ H Q (or_intror Vacant) ltac:(lia))) in C.
   discriminate.
Qed.
Lemma no_hit p b (K:loading) (Fin:ExLoadLast.final s j n (S p) b):
 let q:=ExLoadAgIssue.slot (fst(s(S p))) b in
 PipelineLoadWordMux.cached (fst(s p)) q=true ->
 PipelineLoadPaSelect.hit (fst(s p)) q=false.
Proof.
 intros q C.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 destruct (PipelineLoadField.source _ _ _ _ L E N Tr K _ _ Fin) as (k&c&u&a&G&_&AG&_).
 destruct (PipelineLoadMatch.unique _ _ _ _ _ _ _ Fin G) as [<- <-].
 destruct AG as [_ [X [Y _]]].
 exact (exclusive p q M ltac:(intros r m B;apply N;destruct Fin;lia) ltac:(lia) Q C).
Qed.
Lemma winner p b (K:loading) (Fin:ExLoadLast.final s j n (S p) b):
 let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 CsrIrq.arbitration old st -> PipelineLoadField.address env s j ->
 cache_route (S p) q ->
 In (PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va))
    (PipelineLoadBits.responses e q).
Proof.
 intros e q Arb Addr (V&C&l&W&S0&Y&U). cbn [Nat.pred] in C,S0,Y.
 assert (Compatible:PipelineLoadOffsetData.compatible op (PipelineLoadPhysicalData.raw e q)
     (word (fst(s p)) (LdOwnerRead.ff q 9)) va).
 { left. exact (PipelineLoadDeliveryExact.retained_offset _ _ _ _ L E N0 Tr Arb K p b Fin Addr C
     (no_hit p b K Fin C)). }
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(destruct Fin;lia)) as M.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g J].
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct Fin;lia).
 destruct (PipelineLoadOffsetData.read _ _ _ _ _ M Np Q V C) as [_ Raw].
 pose proof (PipelineLoadOffsetHit.previous _ _ _ _ L E N Tr K p b Fin C) as Fn.
 destruct (PipelineLoadSelect.match_slot _ _ _ J Q (proj1 (andb_prop _ _ C))) as (m&I&Sel&Z).
 destruct (PipelineLoadSelect.unique _ _ l m ltac:(lia) S0 Sel).
 destruct S0 as [[_ [_ [X _]]] _].
 apply in_map_iff. exists (PipelineLoadDirect.lane l). split;[|exact U].
 unfold q,e in *. rewrite Raw,Z,(PipelineLoadDirect.value _ _ _ _ _ _ M W K).
 - unfold PipelineLoadDirect.shifted,PipelineLoadDirect.address. rewrite Y,X.
   rewrite Raw,Z in Compatible. exact (PipelineLoadOffsetData.compatible_value _ _ _ _ Compatible).
 - unfold PipelineLoadDirect.field,PipelineLoadDirect.address. now rewrite Y,X.
Qed.
Definition predicted k r:=
 let d:=fst(s(Nat.pred k)) in let l:=PipelineWriteDuplicate.index_of r in
 if PipelineLoadDirect.chosen d l then Forward.predict d l
 else PipelineLoadExtract.extract op
    (PipelineLoadExtract.lane (word d (ReadZero.id (PipelineLoadRawPins.port l))) va).

Definition ports k q:=map (predicted k) (PipelineLoadLaunchSet.lanes (fst(s(Nat.pred k))) q).
Definition generation k q:=exists h,k=S(S h) /\ PipelineLoadHazard.cause env s q h.
Lemma no_wbd h q (M:DutTrace.legal init env s (S h)) (Q:0<=q<64)
 (One:PipelineLoadUnique.single (fst(s h)) q):
 let d:=fst(s(S h)) in
 LoadLogic.flag d (PipelineWriteRows.bank true q)=true ->
 forall l,(14<=l<18)%nat -> ~PipelineWriteLaunch.wbd d q l.
Proof.
 intros d Bank l0 I W. destruct (ExLoadMux.frame _ _ _ _ M) as (g&H&U).
 destruct (PipelineWriteMixed.aligned _ Q) as [X Y].
 pose proof (proj2 (proj2 W)) as F. rewrite X in F. rewrite Y in Bank.
 pose proof (PipelineOverlap.overlap _ _ H U _ Q F Bank) as D.
 assert (A:PipelineWriteWinner.action d q 17=4).
 { unfold PipelineWriteWinner.action. rewrite (proj1 (PipelineWritePriority.wires _ _ Q I)). exact D. }
 destruct (PipelineWriteWinner.winner g _ q H Q l0 17%nat ltac:(lia) W A) as (l&T&G&_).
 unfold PipelineWriteWinner.target in G. rewrite andb_true_iff,Z.eqb_eq in G.
 pose proof (NpcDeepLdIqLsuPairs.active _ _ _ H I (proj1 W)) as Active.
 pose proof (PipelineWriteEvidence.location d _ I) as Eq.
 rewrite (proj1 (proj2 W)) in Eq.
 apply (PipelineLoadUnique.unique _ _ _ _ _ M One l0 I Active Eq).
 exists l. split;[lia|]. split;[lia|]. split;[exact (proj1 G)|].
 exact (eq_trans (proj2 G) (eq_sym Eq)).
Qed.
Definition displaced k q:=
 let d:=fst(s(Nat.pred k)) in
 (exists r,PipelineLoadLaunchSet.lanes d q=r::nil /\
   PipelineLoadDirect.chosen d (PipelineWriteDuplicate.index_of r)=true) \/
 generation k q /\ exists l,PipelineEpochWinner.winner d q l /\
 PipelineLoadDirect.chosen d l=true /\ word d (PipelineWriteIndex.index l)<>q /\
 (14<l)%nat /\
 forall r,In r (PipelineLoadLaunchSet.lanes d q) ->
   let a:=PipelineWriteDuplicate.index_of r in
   (14<=a<l)%nat /\ PipelineLoadDirect.chosen d a=false /\ PipelineWriteDcl.returned d q a.
Lemma launched p b (K:loading) (NZ:bitSlice x 7 12<>0) (M:DutTrace.legal init env s (S p)) (Fin:ExLoadLast.final s j n (S p) b):
 let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> displaced (S p) q \/ cache_route (S p) q.
Proof.
 intros e q V.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
    (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
 fold e q in X.
 destruct (LoadLogic.flag (fst(s p)) (PipelineWriteRows.bank true q)) eqn:Bank.
 2:{ left. left. cbn [Nat.pred]. rewrite <-X.
     destruct (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as [u A].
     fold e q in A.
     destruct (NpcDeepLdIqLsuPriority.inputs e q) as [|r [|v tail]] eqn:Rows;[contradiction| |].
     2:{ exfalso.
         destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [_ [Sent _]].
         pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as P.
         destruct p as [|h];[lia|].
         pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Pos.
         pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
         pose proof (PipelineLoadPending.exclusive _ _ _ _ L NA h q ltac:(destruct Fin;lia)) as One.
         destruct (PipelineLoadUnique.resolve _ _ _ _ _ M Q One
            (ex_intro _ r (ex_intro _ v (ex_intro _ tail Rows)))) as (i0&l0&_&(_&_&_&_&Bank0)&_).
         apply (Bool.diff_true_false). exact (eq_trans (eq_sym Bank0) Bank). }
     exists r. split;[reflexivity|].
     assert (U:In r (NpcDeepLdIqLsuPriority.inputs e q)) by (rewrite Rows;now left).
     apply filter_In in U as [J T].
     destruct (PipelineWriteDuplicate.layout _ J) as [W [B C]].
     unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
     destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [[Y _]|[_ [_ [F _]]]].
     - exact Y.
     - congruence. }
 destruct (PipelineEpochWinner.priority _ _ _ _ _ M Q V Bank) as (l&Win&Highest).
 destruct (PipelineLoadDirect.chosen (fst(s p)) l) eqn:Y.
 { left. right.
   destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [_ [Sent _]].
   pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as P.
   destruct p as [|h];[lia|].
   pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Pos.
   pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
   pose proof (PipelineLoadPending.exclusive _ _ _ _ L NA h q ltac:(destruct Fin;lia)) as One.
   pose proof (DutEdge.previous _ _ _ _ M) as Prev.
   pose proof (no_wbd h q Prev Q One Bank) as No.
   destruct (Frame.at_edge _ _ _ _ Prev) as [g H].
   assert (Lower:forall u,In u (NpcDeepLdIqLsuPriority.inputs e q) ->
     let a:=PipelineWriteDuplicate.index_of u in
     (14<=a<l)%nat /\ PipelineLoadDirect.chosen (fst(s(S h))) a=false /\
     PipelineWriteDcl.returned (fst(s(S h))) q a).
   { intros u A a.
     apply filter_In in A as [I T].
     destruct (PipelineWriteDuplicate.layout _ I) as [W [B C]].
     unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,C,andb_true_iff,Z.eqb_eq in T.
     destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [F|D].
     { contradiction (No _ W F). }
     pose proof (PipelineWriteDcl.decoded _ _ _ _ H W D) as Ret.
     pose proof (Highest _ W Ret) as Order.
     assert (Ne:PipelineWriteDuplicate.index_of u<>l).
     { intro Eq. rewrite Eq in D. apply Bool.diff_true_false. exact (eq_trans (eq_sym Y) (proj1 D)). }
     split;[unfold a;lia|exact (conj (proj1 D) Ret)]. }
   destruct (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as [u A].
   destruct (Lower _ A) as (W&_&Ret).
   split.
   -      exists h. split;[reflexivity|].
     apply (PipelineLoadHazard.replies _ _ _ _ _ M ltac:(intros a c R;apply NA;destruct Fin;lia) Q Sent V).
     exists (PipelineWriteDuplicate.index_of u),l. split.
     + pose proof (proj1 Win). lia.
     + exact (conj Ret (proj1 (proj2 (proj2 Win)))).
   - exists l. split;[exact Win|]. split;[exact Y|]. split.
     + intro Eq. apply (No l (proj1 Win)). split;[exact Y|]. split;[exact Eq|].
       rewrite <-Eq. exact (PipelineWriteMux.selected _ _ _ H (proj1 Win) Y).
     + split;[lia|]. cbn [Nat.pred]. rewrite <-X. exact Lower. }
 destruct Win as (W&Sel&Ret&_).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g H].
 pose proof (PipelineLoadLaunchSet.returned _ _ _ _ H W Ret Y) as En.
 right. split;[exact V|]. split;[exact (PipelineLoadNormalPort.cache _ _ _ _ _ M Q V Bank)|].
 exists l. split;[exact W|]. split;[exact Sel|]. split;[exact Y|].
 fold e q. rewrite X. apply filter_In.
 assert (I:In (PipelineLoadDirect.lane l) ExLoadQueue.lanes /\
   PipelineWriteDuplicate.index_of (PipelineLoadDirect.lane l)=l).
 { assert (Cases:l=14%nat \/ l=15%nat \/ l=16%nat \/ l=17%nat) by lia.
   destruct Cases as [->|[->|[->| ->]]];split;try reflexivity;repeat first [left;reflexivity|right]. }
 split;[exact (proj1 I)|]. unfold PipelineLoadLaunchSet.selected. rewrite (proj2 I).
 cbn [Nat.pred] in En,Y,Sel. rewrite En. cbn [andb].
 unfold PipelineLoadLaunchSet.slot. change (LoadLogic.flag (fst(s p)) (NpcDeepLdIqLsuHasData.selected l)=false) in Y.
 rewrite Y. apply Z.eqb_eq. exact (proj1 (proj2 (proj2 (proj1 Sel)))).
Qed.
Lemma port_values p b (K:loading) (M:DutTrace.legal init env s (S p))
 (Fin:ExLoadLast.final s j n (S p) b) (Arb:CsrIrq.arbitration old st)
 (Addr:PipelineLoadField.address env s j):
 let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 ->
 PipelineLoadWordMux.device e q=false /\ PipelineLoadBits.responses e q=ports (S p) q.
Proof.
 intros e q V.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Range.
 destruct (Frame.at_edge _ _ _ _ M) as [g Obs].
 split;[exact (proj1 (PipelineLoadTake.inactive _ _ _ Obs Range
    (PipelineLoadNoTake.inactive _ _ _ _ _ M Range V)))|].
 pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
    (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X0.
 fold e q in X0. unfold ports. cbn [Nat.pred]. rewrite <-X0.
 apply map_ext_in. intros r U.
 pose proof U as H. apply filter_In in H as [J T].
 destruct (PipelineWriteDuplicate.layout _ J) as [W [B0 C0]].
 set (l:=PipelineWriteDuplicate.index_of r) in *.
 unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B0,C0,andb_true_iff,Z.eqb_eq in T.
 unfold predicted. cbn [Nat.pred]. fold l.
 rewrite <-(PipelineLoadNormalPort.identity _ J). fold l.
 destruct (PipelineLoadDirect.chosen (fst(s p)) l) eqn:Y.
   - exact (Forward.value _ _ _ _ _ M W Y).
   - destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [[Z _]|[_ [R [Bank _]]]].
     { change (PipelineLoadDirect.chosen (fst(s p)) l=true) in Z. congruence. }
     pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
     pose proof (PipelineLoadNormalPort.cache _ _ _ _ _ M Q V Bank) as C.
     unfold e. rewrite (PipelineLoadDirect.value _ _ _ _ _ op M W K).
     2:{ unfold PipelineLoadDirect.field,PipelineLoadDirect.address. rewrite Y,R.
         exact (PipelineLoadOffsetHit.previous _ _ _ _ L E N Tr K p b Fin C). }
     unfold PipelineLoadDirect.shifted,PipelineLoadDirect.address. rewrite Y,R.
     pose proof (PipelineLoadDeliveryExact.retained_offset _ _ _ _ L E N0 Tr Arb K p b Fin Addr C
       (no_hit p b K Fin C)) as Off.
     unfold PipelineLoadExtract.lane. rewrite !PipelineLoadRealign.offset.
     unfold PipelineLoadRealign.off. fold e q va in Off. now rewrite Off.
Qed.
Lemma port_format p b (K:loading) (M:DutTrace.legal init env s (S p))
 (Fin:ExLoadLast.final s j n (S p) b) (Arb:CsrIrq.arbitration old st)
 (Addr:PipelineLoadField.address env s j):
 let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 collision e q=false -> NpcDeepLdKeep.state e q=9 ->
 (formatted env s j (S p) q <->
 In (PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va))
   (ports (S p) q)).
Proof.
 intros e q D V. destruct (port_values p b K M Fin Arb Addr V) as [B Eq].
 unfold q,e in *. rewrite <-Eq,PipelineLoadBoundary.format. unfold PipelineLoadPhysicalData.matches. cbv zeta.
 rewrite B,V,Z.eqb_refl. split.
 - intro G. destruct (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as [r U].
   apply in_map_iff. exists r. split;[|exact U].
   rewrite <-(PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ D) V U). exact G.
 - intro G. apply in_map_iff in G as (r&Eq0&U).
   rewrite (PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ D) V U). exact Eq0.
Qed.
Lemma distinct_generation p b (K:loading) (NZ:bitSlice x 7 12<>0)
 (M:DutTrace.legal init env s (S p)) (Fin:ExLoadLast.final s j n (S p) b):
 let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 -> forall y z,
 In y (PipelineLoadBits.responses e q) -> In z (PipelineLoadBits.responses e q) ->
 y<>z -> generation (S p) q.
Proof.
 intros e q V y z Y Z Ne.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [Q [Sent _]].
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as P.
 destruct p as [|h];[lia|]. exists h. split;[reflexivity|].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 apply (PipelineLoadHazard.trace _ _ _ _ _ M ltac:(intros a c H;apply NA;destruct Fin;lia) Q Sent V).
 apply in_map_iff in Y as (r&<-&U). apply in_map_iff in Z as (v&<-&W).
 exists r,v. auto.
Qed.
Definition coverage k q target (xs:list Z):=
 (displaced k q -> forall a,In a xs -> (forall y,In y xs -> y=a) -> a=target) /\
 (generation k q -> (exists a b,In a xs /\ In b xs /\ a<>b) ->
   (forall y,In y xs -> y<>target -> Z.lor y target=target) /\
   (displaced k q -> ~In target xs -> forall i,Z.testbit target i=true ->
     exists y,In y xs /\ Z.testbit y i=true)).
Definition multiple k q target:=coverage k q target (ports k q).
Definition response_word d l:=PipelineLoadExtract.extract op
 (PipelineLoadExtract.lane (word d (ReadZero.id (PipelineLoadRawPins.port l))) va).
Definition cache_values d q:=map (fun r=>response_word d (PipelineWriteDuplicate.index_of r))
 (PipelineLoadLaunchSet.lanes d q).
Definition cache_case k q:=
 let d:=fst(s(Nat.pred k)) in
 forall l,PipelineEpochWinner.winner d q l ->
 coverage k q (response_word d l) (cache_values d q).
Lemma cache_exact p b (K:loading) (NZ:bitSlice x 7 12<>0)
 (M:DutTrace.legal init env s (S p)) (Fin:ExLoadLast.final s j n (S p) b):
 let d:=fst(s p) in let e:=fst(s(S p)) in let q:=ExLoadAgIssue.slot e b in
 NpcDeepLdKeep.state e q=9 ->
 LoadLogic.flag d (PipelineWriteRows.bank true q)=true ->
 (cache_case (S p) q <-> multiple (S p) q
   (PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va))).
Proof.
 intros d e q V Bank.
 destruct (PipelineLoadFlushIssued.available _ _ _ _ L E N0 Tr K (S p) b Fin NZ) as [Q [Sent _]].
 pose proof (PipelineLoadNormalPort.cache _ _ _ _ _ M Q V Bank) as C.
 assert (Np:StqFastTypeQNoA.rv32im s (S p)) by (intros r m X;apply N;destruct Fin;lia).
 destruct (PipelineLoadOffsetData.read _ _ _ _ _ M Np Q V C) as [_ Raw].
 fold d e q in Raw.
 assert (Values:ports (S p) q=cache_values d q).
 { unfold ports,cache_values. cbn [Nat.pred]. apply map_ext_in.
   intros r U. unfold predicted. cbn [Nat.pred]. fold d.
   pose proof (PipelineLoadLaunchSet.exact_lanes _ _ _ _ _ M
    (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V)) as X.
   fold d e q in X. fold d in U. rewrite <-X in U. apply filter_In in U as [I T].
   destruct (PipelineWriteDuplicate.layout _ I) as [W [B F]].
   unfold NpcDeepLdIqLsuPriority.matches in T. rewrite B,F,andb_true_iff,Z.eqb_eq in T.
   destruct (PipelineWriteLaunch.launch _ _ _ _ _ _ M W (proj1 T) (proj2 T)) as [A|[A _]].
   - pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ M Q (proj1 (andb_prop _ _ Sent)))) as P.
     destruct p as [|h];[lia|].
     pose proof (PipelineLoadPending.prior _ _ _ _ M h q ltac:(lia) Q Sent V) as Pos.
     pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
     pose proof (PipelineLoadPending.exclusive _ _ _ _ L NA h q ltac:(destruct Fin;lia)) as One.
     contradiction (no_wbd h q (DutEdge.previous _ _ _ _ M) Q One Bank _ W A).
   - change (PipelineLoadDirect.chosen d (PipelineWriteDuplicate.index_of r)=false) in A.
     rewrite A. reflexivity. }
 unfold multiple,cache_case. cbn [Nat.pred]. fold d. rewrite Values,Raw.
 split.
 - intro All. destruct (PipelineEpochWinner.priority _ _ _ _ _ M Q V Bank) as (l&Win&_).
   specialize (All l Win). destruct Win as (_&_&_&_&Eq). fold d e q in Eq.
   rewrite Eq. exact All.
 - intros H l (_&_&_&_&Eq). rewrite Eq in H. exact H.
Qed.
Definition routed k q:=
 let e:=fst(s k) in
 if NpcDeepLdKeep.state e q=?9 then
   if LoadLogic.flag (fst(s(Nat.pred k))) (PipelineWriteRows.bank true q) then cache_case k q
   else multiple k q (PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va))
 else formatted env s j k q.
Lemma uniform xs a target: In a xs -> (forall y,In y xs -> y=a) ->
 (In target xs <-> PipelineLoadBits.accepts xs target).
Proof.
 intros I U. split.
 - intro T. split;[|tauto]. intros y Y. rewrite (U y Y),(U target T). apply Z.lor_diag.
 - intros [No Supply]. destruct (in_dec Z.eq_dec target xs) as [H|H];[exact H|].
   assert (Eq:a=target).
   { apply Z.bits_inj. intro bitno. destruct (Z.testbit target bitno) eqn:B.
     - destruct (Supply H bitno B) as (y&Y&Bit). now rewrite (U y Y) in Bit.
     - pose proof (f_equal (fun z=>Z.testbit z bitno) (No _ I)) as F.
       cbn beta in F. rewrite Z.lor_spec,B,orb_false_r in F. exact F. }
   now rewrite <-Eq.
Qed.
Lemma ordinary_route k q:PipelineLoadNormal.normal s k q -> cache_route k q.
Proof. intros (p&->&V&_&_&C&_&U). exact (conj V (conj C U)). Qed.
Lemma cache_normal k b (K:loading) (Fin:ExLoadLast.final s j n k b):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in cache_route k q -> PipelineLoadNormal.normal s k q.
Proof.
 intros q R.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [g J].
 destruct R as (V&C&l&W&S0&Y&U). cbn [Nat.pred] in C,S0,Y.
 pose proof (no_hit p b K Fin C) as A.
 assert (De:PipelineLoadWordMux.device (fst(s p)) q=false).
 { pose proof (PipelineLoadNoTakeCache.source _ _ _ J Q C).
   destruct (PipelineLoadWordMux.device _ _) eqn:G;[|reflexivity].
   pose proof (PipelineLoadDevicePort.active _ _ _ J Q G). lia. }
 exists p. exact (conj eq_refl (conj V (conj (PipelineLoadNoTake.inactive _ _ _ _ _ M Q V)
   (conj De (conj C (conj A (ex_intro _ l (conj W (conj S0 (conj Y U)))))))))).
Qed.
Definition uncontested:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 cache_route k q /\ collision (fst(s k)) q=false.
Lemma isolated:PipelineLoadOffsetHit.isolated env s j -> uncontested.
Proof.
 intros A NZ k b T q. destruct (A NZ k b T) as [V Iso].
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as M.
 destruct k as [|p];[pose proof (proj1 (proj1 (proj2 T))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
 cbn [Nat.pred] in Iso. split.
 - split;[exact V|exact (PipelineLoadNormalPort.route _ _ _ _ _ _ M (proj1 (proj2 T)) V Iso)].
 - destruct (collision _ _) eqn:C;[|reflexivity].
   unfold collision in C. rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in C.
   exfalso. exact (PipelineLoadNormalPort.ready _ _ _ _ _ M Iso V (proj2 C)).
Qed.
Lemma automatic:loading -> uncontested -> PipelineLoadDeliveryExact.delivered env s j.
Proof.
 intros K U NZ. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&T).
 exists k,b. split;[exact T|]. destruct (U NZ k b T) as [R D].
 unfold PipelineLoadDeliveryExact.sample_at;cbv zeta. destruct (PipelineLoadWordMux.device _ _) eqn:B.
 - pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as M.
   destruct (Frame.at_edge _ _ _ _ M) as [r H].
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1(proj2 T)))) as Q.
   pose proof (PipelineLoadDevicePort.active _ _ _ H Q B). destruct R as [V _]. congruence.
 - apply (proj2 (compact k b T)). unfold aligned_sample. cbv zeta. rewrite D.
   left. exact (cache_normal k b K T R).
Qed.
Lemma route k b (K:loading) (Fin:ExLoadLast.final s j n k b) (NZ:bitSlice x 7 12<>0):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (CsrIrq.arbitration old st -> PipelineLoadField.address env s j -> aligned_sample k q -> routed k q) /\
 (CsrIrq.arbitration old st -> PipelineLoadField.address env s j -> routed k q -> aligned_sample k q).
Proof.
 intro q. unfold aligned_sample,routed. cbv zeta.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct Fin;lia)) as M.
 destruct k as [|p];[pose proof (proj1 (proj1 (proj2 Fin))) as X;rewrite (ExLoadLast.reset_zero _ _ _ M) in X;discriminate|].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ M (proj1 (proj2 Fin)))) as Q.
 set (e:=fst(s(S p))) in *.
 destruct (Z.eqb_spec (NpcDeepLdKeep.state e q) 9) as [V|V].
 2:{ assert (D:collision e q=false) by (unfold collision;rewrite (proj2 (Z.eqb_neq _ _) V);reflexivity).
     rewrite D. split;intros _ _;[intros [H|H];[|exact H]|auto].
     exact (False_rect _ (V (proj1 (ordinary_route _ _ H)))). }
 set (target:=PipelineLoadExtract.extract op
   (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw e q) va)).
 assert (Eq:forall (Arb:CsrIrq.arbitration old st) (Addr:PipelineLoadField.address env s j),
   multiple (S p) q target <-> PipelineLoadBits.accepts (PipelineLoadBits.responses e q) target).
 { intros Arb Addr. unfold multiple,coverage. cbv zeta.
   pose proof (proj2 (port_values p b K M Fin Arb Addr V)) as Ports. fold e q in Ports. rewrite <-Ports.
   split.
   - intros [Single Multi]. destruct (collision e q) eqn:C.
     + unfold collision in C. rewrite andb_true_iff,PipelinePulseCheck.conflict_spec in C.
       destruct C as [_ (r&u&R&U&Ne)].
       assert (R0:In (PipelineLoadEqual.payload e r) (PipelineLoadBits.responses e q)) by now apply in_map.
       assert (U0:In (PipelineLoadEqual.payload e u) (PipelineLoadBits.responses e q)) by now apply in_map.
       destruct (Multi (distinct_generation p b K NZ M Fin V _ _ R0 U0 Ne)
          (ex_intro _ _ (ex_intro _ _ (conj R0 (conj U0 Ne))))) as [Good Other].
       split.
       * intros y I. destruct (Z.eq_dec y target) as [->|Diff];[apply Z.lor_diag|exact (Good y I Diff)].
       * intro Missing. destruct (launched p b K NZ M Fin V) as [Z0|Z0].
         -- exact (Other Z0 Missing).
         -- contradiction (Missing (winner p b K Fin Arb Addr Z0)).
     + destruct (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as [r U].
       assert (I:In (PipelineLoadEqual.payload e r) (PipelineLoadBits.responses e q)) by now apply in_map.
       assert (All:forall y,In y (PipelineLoadBits.responses e q) -> y=PipelineLoadEqual.payload e r).
       { intros y Y. apply in_map_iff in Y as (u&<-&W).
         rewrite <-(PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ C) V W).
         exact (PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ C) V U). }
       apply (proj1 (uniform _ _ _ I All)). destruct (launched p b K NZ M Fin V) as [R|R].
       * now rewrite <-(Single R _ I All).
       * exact (winner p b K Fin Arb Addr R).
   - intro Accept. split.
     + intros _ a I All. symmetry. exact (All _ (proj2 (uniform _ _ _ I All) Accept)).
     + intros _ _. destruct Accept as [Good Other]. split;[intros y I _;apply Good;exact I|auto]. }
 cbn [Nat.pred].
 assert (Case:(if LoadLogic.flag (fst(s p)) (PipelineWriteRows.bank true q)
    then cache_case (S p) q else multiple (S p) q target) <-> multiple (S p) q target).
 { destruct (LoadLogic.flag _ _) eqn:Bank;[exact (cache_exact p b K NZ M Fin V Bank)|reflexivity]. }
 rewrite Case.
 destruct (collision e q) eqn:D.
 - pose proof (PipelineLoadBits.collision_exact _ _ _ _ (S p) b target L E N0 Tr K Fin NZ D) as EqBits.
   unfold collision in D. rewrite andb_true_iff,Z.eqb_eq,PipelinePulseCheck.conflict_spec in D.
   split;intros Arb Addr;rewrite (Eq Arb Addr).
   + intro H. exact (proj2 (proj1 EqBits H)).
   + intro H. apply (proj2 EqBits). exact (conj (PipelineLoadBits.nonzero _ _ _ (proj2 D) H) H).
 - destruct (PipelineLoadNormalPort.lane _ _ _ _ _ _ M (proj1 (proj2 Fin)) V) as [r U].
   assert (Same:In target (PipelineLoadBits.responses e q) <->
       PipelineLoadBits.accepts (PipelineLoadBits.responses e q) target).
   { apply (uniform _ (PipelineLoadEqual.payload e r)).
     - now apply in_map.
     - intros y Y. apply in_map_iff in Y as (u&<-&I).
       rewrite <-(PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ D) V I).
       exact (PipelineLoadNormalCache.head _ _ _ (PipelineLoadBoundary.clear _ _ D) V U). }
   split;intros Arb Addr;rewrite (Eq Arb Addr),<-Same;
     pose proof (proj2 (port_values p b K M Fin Arb Addr V)) as Ports;fold e q in Ports.
   + intros [H|H].
     * exact (winner p b K Fin Arb Addr (ordinary_route _ _ H)).
     * rewrite Ports. exact (proj1 (port_format p b K M Fin Arb Addr D V) H).
   + intro H. right. rewrite Ports in H. exact (proj2 (port_format p b K M Fin Arb Addr D V) H).
Qed.
Definition aligned_return:=bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 routed k (ExLoadAgIssue.slot (fst(s k)) b).
Definition aligned_delivery:=loading -> uncontested \/ aligned_return.
Lemma from_supply (Arb:CsrIrq.arbitration old st) (Addr:PipelineLoadField.address env s j): loading -> PipelineLoadBoundary.supplied env s j -> aligned_return.
Proof.
 intros K Supply NZ k b Fin. apply (proj1 (route k b K Fin NZ) Arb Addr).
 destruct Supply as [Zero|[[Op Dev]|Transfer]];[contradiction| |].
 - apply (proj2 (device_only k b Fin (Dev k b Fin))). fold i x op in Op. rewrite Op. exact Logic.I.
 - destruct (Transfer NZ) as (r&c&G&Y).
   destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ Fin G) as [<- <-].
   exact (proj1 (compact k b Fin) Y).
Qed.
Hypothesis A:CsrIrq.arbitration old st.
Lemma fits:loading -> (LoadHistory.bits op+8*(va mod 4)<=?32)=true.
Proof. exact (fits_arb A). Qed.
Lemma simplify k q: loading -> (sample_at k q <-> observed_sample k q).
Proof.
 intro B. unfold sample_at,observed_sample;cbv zeta.
 destruct (PipelineLoadWordMux.device _ _);[|reflexivity].
 unfold PipelineDeviceOffsets.accepts,device. fold op va. rewrite (fits B).
 destruct (_ =? _);[reflexivity|tauto].
Qed.
Lemma result:loading -> (PipelineLoadDeliveryExact.delivered env s j <-> observed_return).
Proof.
 intro K. rewrite (exact K). split;intros V NZ k b T.
 - exact (proj1 (simplify k (ExLoadAgIssue.slot (fst(s k)) b) K) (V NZ k b T)).
 - exact (proj2 (simplify k (ExLoadAgIssue.slot (fst(s k)) b) K) (V NZ k b T)).
Qed.
Lemma normalize:delivery <-> observed_delivery.
Proof.
 split;intros H K.
 - exact (proj1 (result K) (proj2 (exact K) (H K))).
 - exact (proj1 (exact K) (proj2 (result K) (H K))).
Qed.
Lemma aligned (K:loading) (Addr:PipelineLoadField.address env s j):
 observed_return <-> aligned_return.
Proof.
 assert (Same:forall k b,ExLoadLast.final s j n k b ->
   let q:=ExLoadAgIssue.slot (fst(s k)) b in (observed_sample k q <-> aligned_sample k q)).
 { intros k b Fin q. unfold observed_sample,device. cbv zeta.
   destruct (PipelineLoadWordMux.device _ _) eqn:D;[|exact (compact k b Fin)].
   pose proof (PipelineLoadPaActual.offset _ _ _ _ L E N0 Tr A K _ _ Fin Addr) as Eq.
   change (word (fst(s k)) (LdOwnerRead.ff q 21) mod 4=va mod 4) in Eq.
   rewrite Eq,Z.eqb_refl. symmetry. exact (device_only k b Fin D). }
 split;intros V NZ k b Fin.
 - exact (proj1 (route k b K Fin NZ) A Addr (proj1 (Same k b Fin) (V NZ k b Fin))).
 - exact (proj2 (Same k b Fin) (proj2 (route k b K Fin NZ) A Addr (V NZ k b Fin))).
Qed.
Lemma combined (K:loading) (Addr:PipelineLoadField.address env s j):
 PipelineLoadDeliveryExact.delivered env s j <-> aligned_return.
Proof. exact (iff_trans (result K) (aligned K Addr)). Qed.
(* The isolated writeback check cannot use #19 to infer cache alignment. *)
Definition write_port k q:=
 let d:=fst(s k) in
 if PipelineLoadWordMux.device d q then device (word d 268370) (word d (LdOwnerRead.ff q 21) mod 4)
 else if collision d q then PipelineLoadBits.check d q
    (PipelineLoadExtract.extract op (PipelineLoadExtract.lane (PipelineLoadPhysicalData.raw d q) va))
 else PipelineLoadPhysicalData.matches env s j k q.
Definition writeback:=bitSlice x 7 12<>0 -> forall k b, ExLoadLast.final s j n k b ->
 write_port k (ExLoadAgIssue.slot (fst(s k)) b).
Lemma port k b (K:loading) (F:ExLoadLast.final s j n k b) (NZ:bitSlice x 7 12<>0):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (ExLoadReplay.read s j i=PipelineLoadWord.decoded env s j k q <-> write_port k q).
Proof.
 intro q. refine (iff_trans (PipelineLoadDeliveryExact.local _ _ _ _ L E N0 Tr K k b F NZ) _). cbv zeta.
 pose proof (iff_trans (sample_exact k b K F) (simplify k q K)) as Device.
 unfold PipelineLoadDeliveryExact.sample_at,observed_sample in Device;cbv zeta in Device.
 unfold write_port;cbv zeta. fold q in Device |- *.
 destruct (PipelineLoadWordMux.device _ _) eqn:G;[exact Device|].
 destruct (collision _ _) eqn:C;[exact (PipelineLoadBits.collision_exact _ _ _ _ k b _ L E N0 Tr K F NZ C)|apply format].
Qed.
Theorem register:loading -> (PipelineLoadWrite.value env s j <-> writeback).
Proof.
 intro K. split.
 - intros V NZ k b F. exact (proj1 (port k b K F NZ)
      (proj1 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr A K k b F) V NZ)).
 - intros D NZ. destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr
     (StqFastTypeStore.load_opcode _ K)) as (k&b&F).
   exact (proj2 (PipelineLoadFlushData.replay _ _ _ _ L E N0 Tr A K k b F)
     (fun _=>proj2 (port k b K F NZ) (D NZ k b F)) NZ).
Qed.
End Report.
End PipelineLoadFinalSample.
