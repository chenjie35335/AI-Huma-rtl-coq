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
From Huma Require Import HumaDutPipelinePulseOrigin HumaDutPipelineDrobLoadVpn HumaDutPipelineDataPermLoad
 HumaDutPipelineDataIndices HumaDutPtwNextDrob HumaDutNpcDeepStaTlbLast.
Module PipelineDrobLoadCross.
Definition crossing (env:nat->State) (s:nat->IFF) j:=
 let i:=Slots.slot (env(S j)) in let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 exists b t h z k d,let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 PipelineConsumer.source env s j t (snd v) k /\ (S k<j)%nat /\ snd v<>0 /\ (h<k /\ z<18)%nat /\ PipelineWakeFind.pulse s t (snd v) h d z /\ PipelinePulseOrigin.conflict s h z d /\
 PipelineIntegerWbCross.changed s (PipelineWakeFind.stamp h z) k (fst v) d (snd v).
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


Definition actual:=exists k b h a m l p z d,
 PipelinePulseFinal.route env s j k b h a m l /\
 PipelineWakeFind.pulse s h base p d z /\
 PipelineIntegerWbCross.changed s (PipelineWakeFind.stamp p z) (Nat.pred a) (fst (AddMove.version old j i x)) d base /\
 PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base /\
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base=PipelineRecentValue.alternate s (AddMove.version old j i x) /\
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand /\
 bitSlice (PipelineLoadPaAccept.va (fst(s a)) (ExLoadAgIssue.slot (fst(s k)) b)) 12 32<>
 bitSlice (PipelineDataEffective.address env s j) 12 32.
Lemma evidence (R:PipelineDrobLoadVpn.risk env s j):crossing env s j /\ actual.
Proof.
 destruct R as [(k&b&h&a&m&l&Route0&Nonzero&Hit&Diff) DiffPage].
 fold old i x base operand in Nonzero,Diff,Hit. pose proof Route0 as [Fin0 [Pa [Alloc D]]].
 fold old i n in Fin0,Alloc. pose proof Fin0 as Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 {  destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }

 pose proof D as Issued.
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

 change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite Imm,<-Y in VA. unfold PipelineLoadAgSent.imm in VA. rewrite Z.add_mod_idemp_r in VA by lia.
 assert (Read:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base).
 { destruct Pa as (_&T0&Z&_).
   rewrite (PipelineLoadPrfMux.source _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia)) U0).
   unfold PipelineLoadPrfMux.value_of. rewrite Index.
   pose proof (PipelineLoadEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as G.
   assert (On:PipelineLoadPrfMux.enable (fst(s(Nat.pred a))) l=1) by exact (eq_trans En G).
   fold base. now rewrite On,(proj2 (Z.eqb_neq _ _) Nonzero). }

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
 split.
 - exists false,h,p,z,(Nat.pred a),d.
   refine (conj (PipelineConsumer.load_base env s j k b h a m l K Route0 Nonzero)
    (conj _ (conj Nonzero (conj (conj U1 Z) (conj Pulse (conj _ C)))))).
   + lia.
   + unfold PipelinePulseOrigin.conflict. split;[lia|exact (proj1 (proj2 C))].
 - exists k,b,h,a,m,l,p,z,d. refine (conj Route0 (conj Pulse (conj C (conj Read (conj Alt (conj Diff _)))))).
   fold q. rewrite VA,Read. change (NpcDeepLdIqNetworks.read (fst (s (Nat.pred a))) base=PipelineRecentValue.alternate s (AddMove.version old j i x)) in Alt. rewrite Alt. unfold PipelineDataEffective.address. fold old i x. rewrite K. exact DiffPage.
Qed.
Theorem alarm (R:PipelineDrobLoadVpn.risk env s j):crossing env s j.
Proof. exact (proj1 (evidence R)). Qed.
End Report.
End PipelineDrobLoadCross.
