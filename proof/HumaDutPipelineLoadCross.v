From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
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
From Huma Require Import HumaDutPipelineLoadEnSent.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelinePulseFinal HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadPfFinal HumaDutLdEnable HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadField
 HumaDutCsrIrq HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode HumaDutNpcNextIndirect.

From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
Module PipelineLoadCross.
Import PipelineWakeFind PipelineLoadBase.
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

Definition harmful:=exists k b h a m l,PipelinePulseFinal.route env s j k b h a m l /\
 base<>0 /\ PipelinePulseEvidence.hit env s h base (Nat.pred a) /\
 exists p d z,(p<Nat.pred a /\ z<18)%nat /\ pulse s h base p d z /\ PipelinePulseOrigin.conflict s p z d /\
 PipelineIntegerWbCross.changed s (stamp p z) (Nat.pred a) (fst (AddMove.version old j i x)) d base /\
 PipelineIntegerReplay.merged s (stamp p z) base mod modulus old i<>operand mod modulus old i.
Lemma original:harmful -> PipelineLoadBase.harmful env s j.
Proof.
 intros (k&b&h&a&m&l&R&NZ&Hit&p&d&z&_&_&_&[(u&q&_&_&_&_&_&_&_&_&_&_&_&_&Read&_) _]&Diff).
 exists k,b,h,a,m,l. refine (conj R (conj NZ (conj Hit _))). fold old i x base operand.
 rewrite Read. exact Diff.
Qed.
Lemma changed:harmful -> PipelineLoadFieldOperand.changed env s j.
Proof. intro X. exact (PipelineLoadBase.changed _ _ _ (original X)). Qed.
Theorem narrow:PipelineLoadBase.harmful env s j -> harmful.
Proof.
 intros (k&b&h&a&m&l&R&Nonzero&Hit&Diff).
 exists k,b,h,a,m,l. refine (conj R (conj Nonzero (conj Hit _))).
 destruct R as [Fin [Pa [Alloc D]]]. cbv zeta in Pa,D.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { clear Nonzero. destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 fold old i in Fin. rewrite Tag in Fin. destruct Fin as [T [Write Un]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (Un u ltac:(lia))). }
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 clear Alloc. pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r0&p0&W&Addr).
 destruct D as (Route&U0&_&Tag0&En&VA&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag0 (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W). }

 destruct Hit as (p&z&r&q&[U [Z [StampEq StampTime]]]&Bounds&Bad&Pulse&_).
 pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S r)))) q)).
 exists p,d,z. refine (conj (conj U Z) (conj Pulse (conj (PipelinePulseOrigin.found _ _ _ _ _ StampEq StampTime Bounds Bad) _))).
 assert (Range:0<=PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l<128) by (exact (bitSlice_bounds 151 158 _)).
 rewrite Index in Range. fold old i x base in Nonzero,Range,Diff.
 destruct Route as (w&_&(g&[Eq _]&_)&_).
 destruct Pa as (_&T0&Z0&_).
 assert (C:PipelineIntegerWbCross.changed s (stamp p z) (Nat.pred a) (fst (AddMove.version old j i x)) d base).
 { apply (PipelineIntegerWbCross.later _ _ _ _ L E N0 h m (Nat.pred a) false p d z Alloc ltac:(lia)
     ltac:(change (0<base<128);lia) (conj U Z) Pulse).
   intro X. apply Diff. exact (f_equal (fun y=>y mod modulus old i) X). }
 split;[exact C|]. destruct C as [(vv&qq&_&_&_&_&_&_&_&_&_&_&_&_&Read&_) _].
 rewrite <-Read. exact Diff.
Qed.
Lemma iff_harmful:PipelineLoadBase.harmful env s j <-> harmful.
Proof. split;[apply narrow|apply original]. Qed.
Theorem exact:CsrIrq.arbitration old st -> (PipelineLoadField.address env s j <-> ~harmful).
Proof. intro Arb. rewrite <-iff_harmful. exact (PipelineLoadBase.exact _ _ _ _ L E N0 Tr K Arb). Qed.
End Report.
End PipelineLoadCross.
