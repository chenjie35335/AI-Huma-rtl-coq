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
Module PipelineLoadBase.
Definition modulus old i:=if StqStaMode.direct old then 2^32 else
 if PtwRefFault.table (bitSlice (WalkNext.data old i) 65 97) then 2^12 else 2^22.
Lemma reduce old i a c:
 PipelineLoadPaActual.page old i ((a+c) mod 2^32)=(a+c) mod modulus old i.
Proof.
 unfold PipelineLoadPaActual.page,modulus. destruct (StqStaMode.direct old);[reflexivity|].
 destruct (PtwRefFault.table _);change (bitSlice ?v 0 ?w) with (StqWrite.cut v 0 w);rewrite StqWrite.cut_zero by lia;
 apply Z.mod_mod_divide;[exists 1048576|exists 1024];reflexivity.
Qed.
Lemma cancel a b c m:m<>0 -> ((a+c) mod m=(b+c) mod m <-> a mod m=b mod m).
Proof.
 intro N. split;intro H.
 - replace a with (a+c-c) by lia. replace b with (b+c-c) by lia.
   rewrite <-Zminus_mod_idemp_l,H,Zminus_mod_idemp_l. reflexivity.
 - rewrite <-Z.add_mod_idemp_l,H,Z.add_mod_idemp_l by lia. reflexivity.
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
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let base:=snd (AddMove.version old j i x).
Definition harmful:=exists k b h a m l,PipelinePulseFinal.route env s j k b h a m l /\
 base<>0 /\ PipelinePulseEvidence.hit env s h base (Nat.pred a) /\
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base mod modulus old i<>operand mod modulus old i.
Lemma changed:harmful -> PipelineLoadFieldOperand.changed env s j.
Proof.
 intros (k&b&h&a&m&l&R&NZ&Hit&Diff). exists k,b,h,a,m,l.
 refine (conj R (conj NZ (conj Hit _))). intro Eq. apply Diff. exact (f_equal (fun v=>v mod modulus old i) Eq).
Qed.
Lemma routed k b h a m l:PipelinePulseFinal.route env s j k b h a m l ->
 base<>0 ->
 (PipelineLoadPaActual.page_match env s j <->
 NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base mod modulus old i=operand mod modulus old i).
Proof.
 intros [Fin [Pa [Alloc D]]] Nonzero. cbv zeta in Pa,D.
 pose proof Fin as Fin0.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { clear Nonzero. destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 fold old i in Fin. rewrite Tag in Fin. destruct Fin as [T [Write U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 clear Alloc. pose proof A as Alloc. destruct A as [[Time _] [M _]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 destruct (PipelineLoadRsIndex.address _ _ _ _ _ Lh M O Fault) as (r&p&W&Addr).
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as Imm.
 destruct D as (Route&U0&_&Tag0&En&VA&_).
 assert (Index:PipelineLoadPrfMux.index (fst(s(Nat.pred a))) l=snd (AddMove.version old j i x)).
 { refine (eq_trans Tag0 (eq_trans Addr _)). unfold x. rewrite Y.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N Alloc W). }
 set (q:=ExLoadAgIssue.slot (fst(s k)) b) in *.
 pose proof (DutEdge.previous _ _ _ _ Lk) as Pk.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ Pk Write)) as Q. fold q in Q,Pa,VA.
 assert (Read:PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base).
 { destruct Pa as (_&T0&Z&_).
   rewrite (PipelineLoadPrfMux.source _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (Nat.pred a) P ltac:(lia)) U0).
   unfold PipelineLoadPrfMux.value_of. rewrite Index.
   pose proof (PipelineLoadEnSent.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ Lh) (proj1 M) O Fault) as G.
   assert (On:PipelineLoadPrfMux.enable (fst(s(Nat.pred a))) l=1) by exact (eq_trans En G).
   fold base. now rewrite On,(proj2 (Z.eqb_neq _ _) Nonzero). }
 change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite Read,Imm,<-Y in VA. unfold PipelineLoadAgSent.imm in VA. rewrite Z.add_mod_idemp_r in VA by lia.
 assert (One:PipelineLoadPaActual.page_match env s j <->
   PipelineLoadPaActual.page old i (PipelineLoadPaVa.current (fst(s k)) q)=
   PipelineLoadPaActual.page old i (PipelineLoadEffective.address env s j)).
 { split;[intro H;exact (H k b Fin0)|].
   intros H rr c R. destruct (PipelinePulseFinal.unique _ _ _ _ _ _ _ Fin0 R) as [<- <-]. exact H. }
 rewrite One,(PipelineLoadPaVa.retained _ _ _ _ _ _ _ Pk Q Pa),VA.
 unfold PipelineLoadEffective.address. fold old i x operand.
 rewrite !reduce. apply cancel. unfold modulus. destruct (StqStaMode.direct old);[discriminate|destruct (PtwRefFault.table _);discriminate].
Qed.
Hypothesis Arb:CsrIrq.arbitration old st.
Theorem exact:PipelineLoadField.address env s j <-> ~harmful.
Proof.
 rewrite (PipelineLoadPaActual.exact _ _ _ _ L E N0 Tr Arb K).
 split.
 - intros H (k&b&h&a&m&l&R&NZ&Hit&Diff). exact (Diff (proj1 (routed _ _ _ _ _ _ R NZ) H)).
 - intro No. apply (proj1 (PipelineLoadPaActual.exact _ _ _ _ L E N0 Tr Arb K)).
   apply (PipelineLoadFieldMapped.recover _ _ _ _ L E N0 Tr Arb K).
   intros (k&b&h&a&m&l&R&NZ&Hit&_).
   apply (proj2 (PipelineLoadPaActual.exact _ _ _ _ L E N0 Tr Arb K)).
   apply (proj2 (routed _ _ _ _ _ _ R NZ)).
   destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s(Nat.pred a))) base mod modulus old i)
      (operand mod modulus old i)) as [Eq|Diff];[exact Eq|].
   exfalso. apply No. exists k,b,h,a,m,l. exact (conj R (conj NZ (conj Hit Diff))).
Qed.
End Report.
End PipelineLoadBase.
