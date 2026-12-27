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
From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
From Huma Require Import HumaDutPipelineRecentValue HumaDutPipelineConsumer HumaDutPipelineIntegerWbCross HumaDutPipelineDrobLoadVa HumaDutPipelinePulseEvidence HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadEnSent HumaDutPipelineLoadRsIndex HumaDutPipelineLoadPrfMux HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutNpcNextIndirect HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgSent HumaDutCsrPathFlow HumaDutPipelineLoadAgLatch HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutPipelineLoadAgStay HumaDutGprLastOp HumaDutWbRobOrdinary HumaDutPipelineLoadPaAccept HumaDutPipelineLoadAgOwner.
Module PipelineDrobLoadVpn.
Import PipelineWakeFind.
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
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let base:=snd (AddMove.version old j i x).


Definition project v:=bitSlice ((v+NpcNextIndirect.immediate x) mod 2^32) 12 32.
Definition risk:=PipelineLoadFieldOperand.changed env s j /\
 project (PipelineRecentValue.alternate s (AddMove.version old j i x))<>project operand.
Lemma source k b (Fin0:ExLoadLast.final s j (ExLoadRetire.robno old i) k b) (NoRisk:~risk):
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists h m a, ExLoadAgHistory.paired s k q (S h) a /\
 WbRobNonzero.allocated_lane s j n h m /\
 bitSlice (PipelineLoadPaAccept.va (fst(s a)) q) 12 32=bitSlice (PipelineLoadEffective.address env s j) 12 32.
Proof.
 cbv zeta. pose proof Fin0 as Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { clear NoRisk. destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }

 pose proof D as Issued.
 assert (Route0:PipelinePulseFinal.route env s j k b h a m l).
 { exact (conj Fin0 (conj Pa (conj Alloc D))). }
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 clear Alloc. pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r0&p0&W0&Addr).
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as Imm.
 destruct D as (Route&U0&_&Tag0&En&VA&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag0 (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W0). }
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 pose proof (DutEdge.previous _ _ _ _ Lk) as Pk.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ Pk W)) as Q. fold q in Q,Pa,VA.

 split;[exact Tag|]. exists h,m,a. split;[exact Pa|]. split;[exact Alloc|].
 change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite Imm,<-Y in VA. unfold PipelineLoadAgSent.imm in VA. rewrite Z.add_mod_idemp_r in VA by lia.
 rewrite VA.
 change (project (PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l)=project operand).
 destruct (Z.eq_dec base 0) as [Zero|Nonzero].
 { assert (Val:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand).
   { refine (PipelineLoadFieldOperand.sample _ _ _ _ L E N0 Tr K k b Fin0 _ h m a l Pa Alloc Issued).
     intros h0 m0 a0 l0 P0 A0 D0 Diff NZ0. contradiction. }
   rewrite Val. reflexivity. }
 assert (Read:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base).
 { destruct Pa as (_&T0&Z&_).
   rewrite (PipelineLoadPrfMux.source _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia)) U0).
   unfold PipelineLoadPrfMux.value_of. rewrite Index.
   pose proof (PipelineLoadEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as G.
   assert (On:PipelineLoadPrfMux.enable (fst(s(Nat.pred a))) l=1) by exact (eq_trans En G).
   fold base. now rewrite On,(proj2 (Z.eqb_neq _ _) Nonzero). }

 destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base) operand) as [Same|Diff].
 { rewrite Read,Same; reflexivity. }
 destruct (PipelinePulseCheck.check s h base (Nat.pred a)) eqn:Check.
 { assert (Val:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand).
   { refine (PipelineLoadFieldOperand.sample _ _ _ _ L E N0 Tr K k b Fin0 _ h m a l Pa Alloc Issued).
     intros h0 m0 a0 l0 P0 A0 D0 Diff0 NZ0.
     destruct (PipelinePulseFinal.paired _ _ _ _ _ _ _ Pa P0) as [<- <-]. exact (PipelinePulseRetire.checked _ _ _ _ _ Check). }
   now rewrite Val. }
 pose proof (PipelinePulseFinal.locate init env s j L N0 h base (Nat.pred a) ltac:(destruct Pa as (_&_&R&_);lia) Check) as Hit.
 assert (Changed:PipelineLoadFieldOperand.changed env s j).
 { exists k,b,h,a,m,l. exact (conj Route0 (conj Nonzero (conj Hit Diff))). }
 destruct Hit as (p&z&r&q0&[U1 [Z [StampEq StampTime]]]&Bounds&Bad&Pulse&_).
 pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S r)))) q0)).
 assert (Range:0<=PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l<128) by (exact (bitSlice_bounds 151 158 _)).
 rewrite Index in Range. fold old i x base in Range.
 destruct Route as (w&_&(g&[Eq _]&_)&_).
 destruct Pa as (_&T0&Z0&_).
 pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 h m (Nat.pred a) false p d z Alloc ltac:(lia)
     ltac:(change (0<base<128);lia) (conj U1 Z) Pulse Diff) as C.
 pose proof (PipelineRecentValue.value _ _ _ _ L E N0 h d p z (Nat.pred a) false
   (PipelineConsumer.load_base env s j k b h a m l K Route0 Nonzero) ltac:(lia) Pulse C) as Alt.
 rewrite Read. refine (eq_trans (f_equal project Alt) _).
 destruct (Z.eq_dec (project (PipelineRecentValue.alternate s (AddMove.version old j i x))) (project operand)) as [Eq0|Ne];[exact Eq0|exfalso]. exact (NoRisk (conj Changed Ne)).
Qed.
Lemma origin (D:StqStaMode.direct old=false) (Permit:PipelineSv32Load.permit old i=true)
 (No:~risk) :
 exists p u,(0<p<j)%nat /\ (u<4)%nat /\ NpcDeepLoadTlbRecord.origin s j i p u /\
 PipelineDataMatch.va (fst(s p)) u=bitSlice (PipelineDataEffective.address env s j) 12 32.
Proof.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
 destruct (source k b Fin No) as (Tag&h&m&a&Pa&A&VA).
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
 - rewrite (PipelineDrobLoadVa.slice env s j (fst(s p)) u U).
   rewrite (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ Pk ltac:(intros y z G;apply NA;lia)
    Q Pa (proj1 Last) (proj1 W) (proj1(proj2 W))),VA.
   unfold PipelineDataEffective.address. fold old i x. rewrite K. reflexivity.
Qed.
End Report.
End PipelineDrobLoadVpn.
