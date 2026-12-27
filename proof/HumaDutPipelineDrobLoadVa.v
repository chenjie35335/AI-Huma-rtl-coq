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
From Huma Require Import HumaDutPipelineDataEffective HumaDutPipelineDataMatch HumaDutWalkNextBarePhase HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaMode HumaDutPipelineLoadEffective HumaDutPipelineSv32Load.
Module PipelineDrobLoadVa.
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
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Lemma slice d u:(u<4)%nat -> PipelineDataMatch.va d u=bitSlice (PipelineLoadPaMode.virt d (NpcDeepLoadTlbLane.path_at u)) 12 32.
Proof.
 intro I. change (PipelineDataMatch.va d u=StqWrite.cut (PipelineLoadPaMode.virt d (NpcDeepLoadTlbLane.path_at u)) 12 20).
 unfold PipelineLoadPaMode.virt.
 change (PipelineDataMatch.va d u=StqWrite.cut (StqWrite.cut (word d (Bus.key (PipelineLoadPaMode.offset (NpcDeepLoadTlbLane.path_at u)))) 45 32) 12 20).
 rewrite WalkPhase.nested by lia. do 4 (destruct u;[reflexivity|]);lia.
Qed.
Lemma origin (D:StqStaMode.direct old=false) (Permit:PipelineSv32Load.permit old i=true)
 (No:~PipelineLoadFieldOperand.changed env s j) :
 exists p u,(0<p<j)%nat /\ (u<4)%nat /\ NpcDeepLoadTlbRecord.origin s j i p u /\
 PipelineDataMatch.va (fst(s p)) u=bitSlice (PipelineDataEffective.address env s j) 12 32.
Proof.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
 destruct (PipelineLoadFieldOperand.source _ _ _ _ L E N0 Tr K k b Fin No) as (Tag&h&m&a&Pa&A&Fn&VA).
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 fold i old n in Tag,A. fold old i in Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 Fin) as T.
 pose proof (PipelineLoadPf.by_opcode _ _ _ _ k b L E N Tr (StqFastTypeStore.load_opcode _ K) Fin) as NoPf.
 pose proof (PipelineLoadReturned.valid init env s k _ b (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia))
     ltac:(intros u m0 T0;apply NA;lia) (proj1 (bitSlice_bounds 27 34 _)) (proj1 (proj2 Fin)) NoPf) as Valid.
 pose proof (WbRobRetained.prefix _ _ _ _ k P ltac:(lia)) as Pk.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ Pk (proj1(proj2 Fin))) as [Q X].
 fold q in Q,X,Valid. rewrite Tag in X.
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ Pk Q Pa) as [[Empty _]|[p [Last _]]].
 { unfold PipelineLoadPaStep.result in Empty. rewrite Valid in Empty. discriminate. }
 pose proof (PipelineDelivery.resident _ _ _ _ i h m L E N A) as C.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as Slot. fold i in Slot.
 assert (Range:(0<p<j)%nat) by (destruct Pa as (_&Time&_);destruct Last as [Z _];lia).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (PipelineLoadPaWire.at_port _ _ _ H Q (proj1 (proj2 Last))) as (l&W&V&_).
 destruct (proj1 W) as [Y Z].
 set (u:=(l-14)%nat).
 assert (U:(u<4)%nat) by (unfold u;lia).
 assert (Id:l=NpcDeepLoadTlbLane.path_at u) by (unfold NpcDeepLoadTlbLane.path_at,u;lia).
 rewrite Id in W,V.
 pose proof (NpcDeepLoadTlbPriority.unique init env s j k q h m n a p i u P NA ltac:(lia) Q Pa X A C Tag Last U W V) as Unique.
 exists p,u. split;[exact Range|]. split;[exact U|]. split.
 - exact (NpcDeepLoadTlbOwner.assigned _ _ _ _ _ p u P Slot (proj2 Range) U V Permit D Unique).
 - rewrite slice by exact U.
   rewrite (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ Pk ltac:(intros y z G;apply NA;lia)
    Q Pa (proj1 Last) (proj1 W) (proj1(proj2 W))),VA.
   unfold PipelineDataEffective.address. fold old i x. rewrite K. reflexivity.
Qed.
End Report.
End PipelineDrobLoadVa.
