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
Module PipelineLoadFieldOperand.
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
Definition changed:=exists k b h a m l,PipelinePulseFinal.route env s j k b h a m l /\
 base<>0 /\ PipelinePulseEvidence.hit env s h base (Nat.pred a) /\
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand.
Lemma original:changed -> PipelinePulseFinal.witness env s j.
Proof.
 intros (k&b&h&a&m&l&R&NZ&Hit&_). exists k,b,h,a,m,l. exact (conj R (conj NZ Hit)).
Qed.
Lemma sample k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 (NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand -> snd (AddMove.version old j i x)<>0 ->
 PipelineStoreBoth.pending env s h (snd (AddMove.version old j i x)) (Nat.pred a))) ->
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand).
Proof.
 intros Fin. cbv zeta. intros Rs h m a l Pa A D. specialize (Rs h m a l Pa A D).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r&p&W&Addr).
 destruct D as (Route&U&_&Tag&En&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W). }
 destruct Pa as (_&T&Z&_). pose proof (proj1 Fin) as R.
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
   { intros y w u H Y0. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
     - unfold HumaDutPipelineWakeFind.PipelineWakeFind.stamp. destruct (u<?4)%nat;lia.
     - exact (Read y w u H Y0). }
   pose proof (PipelineLoadBusyLaunch.earlier _ _ _ _ _ Route) as Early.
   pose proof (PipelineLoadBusyLaunch.exposed _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia))
     (proj1 M) Route G) as Exp.
   unfold v,AddMove.version in Phys,D,Nonzero,Have |- *.
   fold i old x. destruct (bitSlice x 15 20=?0) eqn:Zero;[contradiction|].
   apply Z.eqb_neq in Zero. pose proof (bitSlice_bounds 15 20 x) as Range. change (0<=bitSlice x 15 20<32) in Range.
   exact (NpcDeepStaTlbBusyEffective.shared init env s j i h m (Nat.pred a) (bitSlice x 15 20) x L E B
     (StqFastTypeQNoA.plain _ _ _ _ L N0) Alloc ltac:(lia) eq_refl Early Exp ltac:(lia) ltac:(fold old;lia) Phys Have).
Qed.
Lemma source k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 ~changed ->
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists h m a, ExLoadAgHistory.paired s k q (S h) a /\
 WbRobNonzero.allocated_lane s j n h m /\
 snd (ExLoadAgFinal.source s a q)=LoadHistory.funct3 (LoadHistory.key x) /\
 PipelineLoadPaAccept.va (fst(s a)) q=PipelineLoadEffective.address env s j.
Proof.
 intros Fin. cbv zeta. intros Rs. pose proof Fin as Fin0.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { clear Rs. destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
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
 assert (Check:NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base<>operand -> snd (AddMove.version old j i x)<>0 ->
   PipelineStoreBoth.pending env s h (snd (AddMove.version old j i x)) (Nat.pred a)).
 { intros Diff B0. apply PipelinePulseRetire.checked. apply not_false_iff_true. intro Err.
   apply Rs. exists k,b,h,a,m,l. split.
   - split;[exact Fin0|exact (conj Pa (conj Alloc D))].
   - split;[exact B0|]. split;[|exact Diff]. apply (PipelinePulseFinal.locate init env s j L N0).
     + destruct Pa as (_&_&R&_). lia.
     + exact Err. }
 assert (Val:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand).
 { refine (sample k b ltac:(exact Fin0) _ h m a l Pa A D).
   intros h0 m0 a0 l0 P0 _ _.
   destruct (PipelinePulseFinal.paired _ _ _ _ _ _ _ Pa P0) as [-> ->]. exact Check. }
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 pose proof A as A0. destruct A as [[Time _] [[M _] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ h P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ Lh M O Fault) as Imm.
 pose proof (PipelineLoadAgSent.f3 _ _ _ _ _ Lh M O Fault) as Fn.
 destruct D as (_&_&_&_&_&VA&C).
 split;[exact Tag|]. exists h,m,a. split;[exact Pa|]. split;[exact A0|]. split.
 - rewrite C, PipelineLoadAgRoute.f3 by exact (StqFastTypeStore.load_opcode _ K). fold i x. unfold x. rewrite Y. exact Fn.
 - rewrite VA,Val. change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite Imm,<- Y. unfold PipelineLoadAgSent.imm. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.
End Report.
End PipelineLoadFieldOperand.
