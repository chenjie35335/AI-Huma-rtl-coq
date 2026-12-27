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
From Huma Require Import HumaDutPipelineDiagLoadVa HumaDutPipelineDiagLoadFault HumaDutPipelineSyncDirection
 HumaDutPipelineSyncDrive HumaDutPipelineSyncSelected HumaDutPipelineTrapDiag HumaDutPipelineTrapStepPulse HumaDutPipelineTrapStepRecords
 HumaDutCsrIrq HumaDutRobDonePhysical HumaDutStqFastTypeQNoA HumaDutPriority HumaDutSlots HumaDutPipelineDiagLoadWriter
 HumaDutPipelineTrapStepDemand HumaDutPipelineTrapBackReduced HumaDutPipelineDiagLoadRead HumaDutPipelineDiagLoadPins
 HumaDutPipelineLoadPaVa HumaDutPipelineDrobLdAge HumaDutNpcDeepLdWindow HumaDutWbRobGeneration HumaDutWbRobEnqueue
 HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArrival HumaDutNpcDeepLdIqGuard
 HumaDutExLoadAgFinal HumaDutLdOwnerHistory HumaDutPipelineSyncOpcode HumaDutCsrPathCompletion HumaDutPipelineDataEffective.
From Huma Require Import HumaDutPipelineLoadPfFlags HumaDutPipelineLoadAgDecode HumaDutStqFastTypeReplay.
From Huma Require Import HumaDutPipelineDiagLoadClear.
Module PipelineDiagLoadEffective.
Import PipelineSyncDrive PipelineDiagLoadPins NpcDeepLdWindow WbRobRetained.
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

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let base:=snd (AddMove.version old j i x).
Hypothesis Y0:CsrIrq.synchronous old=true.
Hypothesis Page:word old 89888=32.
Hypothesis loads:LoadHistory.loads (LoadHistory.key x)=true.
Definition route h m p b a l:=
 let q:=addr (fst(s p)) b in
 WbRobGeneration.origin env s j n h m /\ (S h<p<j)%nat /\ (6<=b<10)%nat /\
 PipelineSyncDrive.active (fst(s p)) n b /\ PipelineLoadPfFlags.fault (fst(s p)) b=true /\ PipelineTrapDiag.written env s j=Some (value_at (fst(s p)) b) /\
 ExLoadAgHistory.paired s p q (S h) a /\ PipelineLoadAgOwner.issued env s a q h m l.
Lemma routed:exists h m p b a l,route h m p b a l /\
 PipelineTrapDiag.written env s j=Some (PipelineLoadPaAccept.va (fst(s a)) (addr (fst(s p)) b)).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (Pg:PipelineTrapStepRecords.page s j) by (right;exact Page).
 destruct (PipelineSyncSelected.last _ _ _ _ L E N Y0 Pg) as (t&u&p&b&Orig&Time&B&F&Written&Silent).
 fold old i n in Orig,F,Silent.
 pose proof (proj2 (PipelineSyncDirection.port _ _ _ _ _ _ n _ _ L E N Y0 Pg eq_refl Orig Time B F) Page) as U.
 unfold fires in F. rewrite (proj2 (Nat.ltb_lt _ _) U) in F. destruct F as [Active R].
 assert (Fault:PipelineLoadPfFlags.fault (fst(s p)) b=true).
 { unfold n,i in Orig,R,Silent. rewrite (PipelineTrapStepPulse.first _ _ _ _ L E Y0) in Orig,R,Silent.
   exact (PipelineDiagLoadFault.last _ _ _ _ _ _ p b P NA Orig Time ltac:(lia) Active R Silent Page). }
 pose proof (prefix _ _ _ _ p P ltac:(lia)) as D.
 destruct (PipelineDiagLoadRead.read _ _ _ _ b n D ltac:(lia) Fault R) as (Q&Sent&Z0&Data).
 pose proof (PipelineDrobLdAge.alloc _ _ _ _ _ _ _ _ _ P NA Orig Time Q Sent Z0) as Span.
 set (q:=addr (fst(s p)) b) in *.
 destruct (NpcDeepLdIqAgAge.origin _ _ _ _ q n (prefix _ _ _ _ (S p) P ltac:(lia))
   ltac:(intros x0 y0 z0;apply NA;lia) ltac:(lia) Q Sent Z0) as (k&a&Pa&_&Index&_).
 pose proof (proj1 Pa) as R0. rewrite (recent _ _ _ _ Span) in R0. injection R0 as EQ;subst k.
 pose proof (ExLoadAgFinal.allocation _ _ _ _ _ Pa) as A.
 pose proof Pa as [_ [T [J0 [Ac _]]]].
 pose proof (prefix _ _ _ _ (S a) P ltac:(lia)) as La.
 assert (Na:StqFastTypeQPlain.no_atomic s (S a)) by (intros t0 l H;apply NA;lia).
 destruct (PipelineLoadAgDecode.find _ _ _ _ _ La Na Q ltac:(lia) Ac) as (h&m&l&Ev&Issued).
 pose proof (DutEdge.previous _ _ _ _ La) as Ka.
 pose proof (proj1 (NpcDeepLdIqGuard.issued_once _ _ _ _ P (NpcDeepLdIqLsuBack.guards _ _ _ _ P NA)
   a ltac:(lia) q Q (NpcDeepLdArrival.prior _ _ _ _ _ Ka Q ltac:(lia) Ac) (S h) m ltac:(lia) Ev)) as A0.
 rewrite A in A0. injection A0 as Eq. subst h.
 destruct Ev as (Tm&[En _]&_&ZY&_).
 rewrite <- (LdOwnerHistory.reconstructed _ _ _ _ _ Ka Q) in ZY.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) P ltac:(lia))) as [d H].
 assert (Eq:m=u) by exact (WbRobEnqueue.same _ _ _ _ _ H (conj En (eq_trans (f_equal (@fst Z Z) ZY) Index)) (proj2 Orig)).
 subst u. exists t,m,p,b,a,l. split.
 - exact (conj Orig (conj Time (conj (conj (proj1 B) U) (conj (conj Active R) (conj Fault (conj Written (conj Pa Issued))))))).
 - rewrite Written,PipelineDiagLoadWriter.port by lia. rewrite Data,(PipelineLoadPaVa.retained _ _ _ _ _ _ _ D Q Pa). reflexivity.
Qed.
Definition changed:=exists h m k b a l,route h m k b a l /\
 base<>0 /\ PipelinePulseEvidence.hit env s h base (Nat.pred a) /\
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand.
Lemma sample h m k b a l:route h m k b a l -> ~changed ->
 PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand.
Proof.
 intros Rt No. pose proof Rt as [Orig [Time0 [_ [_ [_ [_ [Pa D]]]]]]].
 pose proof loads as K.
 assert (Rs:NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand -> base<>0 ->
   PipelineStoreBoth.pending env s h base (Nat.pred a)).
 { intros Diff B0. apply PipelinePulseRetire.checked. apply not_false_iff_true. intro Err.
   apply No. exists h,m,k,b,a,l. split;[exact Rt|]. split;[exact B0|]. split;[|exact Diff].
   apply (PipelinePulseFinal.locate init env s j L N0);[destruct Pa as (_&_&U&_);lia|exact Err]. }
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) Orig)) as A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (PipelineDiagLoadClear.clear _ _ _ _ L E N Y0 Page) as Fault.
 pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 fold i in Fault. unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r&p&W&Addr).
 destruct D as (Route&U&_&Tag&En&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W). }
 destruct Pa as (_&T&Z&_). 
 rewrite (PipelineLoadPrfMux.source _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia)) U).
 unfold PipelineLoadPrfMux.value_of,operand. rewrite Index.
 destruct (Z.eq_dec (snd (AddMove.version old j i x)) 0) as [Zero|Nonzero].
 - unfold StqDataVersion.fetch. fold i old x. rewrite Zero,Z.eqb_refl,orb_true_r. reflexivity.
 - pose proof (PipelineLoadEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as G.
   assert (On:PipelineLoadPrfMux.enable (fst(s(Nat.pred a))) l=1) by exact (eq_trans En G).
   rewrite On,(proj2 (Z.eqb_neq _ _) Nonzero).   destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base) operand) as [Eq|Diff];[exact Eq|].
   pose proof (Rs Diff Nonzero) as Read.
   assert (D:0<=PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l<128) by (exact (bitSlice_bounds 151 158 _)).
   rewrite Index in D.
   set (v:=AddMove.version old j i x) in *.
   assert (Phys:word (fst(s(S h))) (CsrPathIqRs1.ren m)=snd v).
   { rewrite <- Index. refine (eq_trans _ (eq_sym Tag)).
     rewrite <- (CsrPathIqRs1.latchR _ _ _ _ _ Lh (proj1 M)).
     change (word (fst(s(S h))) (CsrPathIqRs1.ren m)=StqWrite.cut (word (fst(s(S h))) (CsrPathIqRs1.ren m)) 0 7).
     rewrite StqWrite.cut_zero by lia. symmetry. apply Z.mod_small.
     destruct (Frame.at_edge _ _ _ _ Lh) as [d H].
     exact (PipelineLoadOperand.full_tag _ _ _ H (proj1 M)). }
   assert (Have:NpcDeepStaTlbBusyEffective.inputs env s h (snd v) (Nat.pred a)).
   { intros y w u H Y1. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
     - unfold HumaDutPipelineWakeFind.PipelineWakeFind.stamp. destruct (u<?4)%nat;lia.
     - exact (Read y w u H Y1). }
   pose proof (PipelineLoadBusyLaunch.earlier _ _ _ _ _ Route) as Early.
   pose proof (PipelineLoadBusyLaunch.exposed _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia))
     (proj1 M) Route G) as Exp.
   unfold v,AddMove.version in Phys,D,Nonzero,Have |- *.
   fold i old x. destruct (bitSlice x 15 20=?0) eqn:Zero;[contradiction|].
   apply Z.eqb_neq in Zero. pose proof (bitSlice_bounds 15 20 x) as Range. change (0<=bitSlice x 15 20<32) in Range.
   exact (NpcDeepStaTlbBusyEffective.shared init env s j i h m (Nat.pred a) (bitSlice x 15 20) x L E B
     (StqFastTypeQNoA.plain _ _ _ _ L N0) Alloc ltac:(lia) eq_refl Early Exp ltac:(lia) ltac:(fold old;lia) Phys Have).
Qed.
Theorem written:~changed -> PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j).
Proof.
 intro No. destruct routed as (h&m&k&b&a&l&Rt&W).
 pose proof (sample _ _ _ _ _ _ Rt No) as V.
 destruct Rt as (Orig&Time&_&_&_&_&_&_&_&_&_&_&VA&_).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSyncOpcode.replay _ _ _ _ _ _ _ P Orig) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (PipelineDiagLoadClear.clear _ _ _ _ L E N Y0 Page) as Fault.
 pose proof (StqFastTypeStore.load_opcode _ loads) as O.
 fold i in Fault. unfold x in O. rewrite Y in O,Fault.
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ (prefix _ _ _ _ h P ltac:(lia)) (proj1 (proj1 (proj2 Orig))) O Fault) as Imm.
 change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite W,VA,V,Imm,<-Y. unfold PipelineLoadAgSent.imm. rewrite Z.add_mod_idemp_r by lia.
 unfold PipelineDataEffective.address. fold old i x. rewrite loads. reflexivity.
Qed.
End Report.
End PipelineDiagLoadEffective.
