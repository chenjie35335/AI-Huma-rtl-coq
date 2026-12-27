From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutEnvironment HumaDutRefinement HumaDutValidation
 HumaDutCheckerOnly HumaDutChecker.
From Huma Require Import HumaDutPipelineDualChecker HumaDutPipelineBruBusyFault
 HumaDutPipelineBruBusyChecker HumaDutPipelineMemoryChecker HumaDutPipelinePulseEvidence
 HumaDutPipelinePulseFinal HumaDutPipelinePulseStore HumaDutPipelineIrqTarget
 HumaDutPipelineDirect HumaDutPipelineBranch HumaDutPipelineWalk HumaDutPipelineFetchReport
 HumaDutPipelineLoadChecker HumaDutPipelineLoadChosen HumaDutPipelineLoadReport HumaDutPipelineStoreReport
 HumaDutKnownMismatch HumaDutGprPositiveLookup HumaDutStqFastTypeQNoA HumaDutStqProtocol
 HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch HumaDutSlots HumaDutPriority
 HumaDutBus HumaDutIrqWinner HumaDutFaultData HumaDutFetchValid HumaDutCsrEvent
 HumaDutTrapNextAdmits HumaDutTrapNextVector HumaDutTrapNextEpc HumaDutSeip
 HumaDutSafety HumaDutEdge HumaDutFrame HumaDutWbRobRetained HumaDutResetFifthSafe.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutPipelineTrapTop HumaDutStqStaMode HumaDutReadTrace
 HumaDutEdgeRetire HumaDutRetirement HumaDutPipelineStoreChecker.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineClosure HumaDutPipelineEpochScan HumaDutPipelineLoadHazard
 HumaDutPipelineStoreWindow HumaDutPipelineStoreResidency HumaDutPipelineLoadGuarded
 HumaDutCsrPathCommand HumaDutRobDoneSpan HumaDutPipelineLoadEqual HumaDutPipelineEpochService.
From Huma Require Import HumaDutLoadCore HumaDutStqFastTypeStore HumaDutNpcDeepVector.
Import LoadLogic.
From Huma Require Import HumaDutPipelineRetirement HumaDutPipelineBruBusyStable
 HumaDutPipelineLoadCommon HumaDutPipelinePassive HumaDutNormalBank HumaDutSequential
 HumaDutPipelineSv32Store HumaDutPipelineStoreMasks HumaDutPipelineStoreStrobe
 HumaDutStqFastTypeQBSingleChecker HumaDutPipelineStoreFault HumaDutPipelineIntegerReport
 HumaDutPipelineArithmetic HumaDutArithmetic HumaDutFrontTranslation HumaDutFrontRetired
 HumaDutWalkNextMode HumaDutCsrPathExact.
From Huma Require Import HumaDutNpcDeepRob.
From Huma Require Import HumaDutWalkNextBareFtq HumaDutPipelineFtqFault HumaDutMatchDiagVa HumaDutMatchDiagJoint
 HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutOrdinaryEntry HumaDutFaultPage
 HumaDutNpcFetch HumaDutPipelineSv32Load HumaDutPipelineDualWitness HumaDutPipelineConsumer
 HumaDutPipelinePulseLoad HumaDutPipelinePulseRetire HumaDutPipelineLoadWindow
 HumaDutPipelineStable HumaDutPipelineBruBusyWitness.
From Huma Require Import HumaDutPipelineTranslatedBranch HumaDutPipelineTranslatedLoad HumaDutLdEnable.
From Huma Require Import HumaDutPipelineTranslated.
From Huma Require Import HumaDutPipelineIntegerWalk HumaDutPipelineBranchRecords
 HumaDutPipelineBranchTarget HumaDutPipelineStoreExact HumaDutPipelineLoadExact
 HumaDutPipelineLoadWriteExact HumaDutPipelineLoadWrite HumaDutPipelineLoadBoundary
 HumaDutPipelineLoadRecords.
From Huma Require Import HumaDutPipelineOrdinaryExact HumaDutPipelineRegular
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutPipelineSv32Load
 HumaDutPipelineBruBusyFault HumaDutKnownMismatch HumaDutPipelineLoadFlushBank
 HumaDutPipelineTrapEvent HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineRegularReport HumaDutPipelineBranchIndependent
 HumaDutPipelineIntegerBundle HumaDutPipelineConsumer HumaDutPipelineDualWitness
 HumaDutPipelineDirect HumaDutPipelineImpact HumaDutMoveRoute HumaDutPipelineDualChecker
 HumaDutPipelineStoreSplit HumaDutPipelineLoadField HumaDutPipelineRetirement.
From Huma Require Import HumaDutPipelineLoadFieldMapped.
From Huma Require Import HumaDutPipelineLoadFlushValue.
From Huma Require Import HumaDutPipelineFiltered HumaDutPipelineLoadBundle HumaDutPipelineStoreBundle HumaDutPipelineBranchRecords HumaDutIrqExact HumaDutPipelineIrqAdmits.
From Huma Require Import HumaDutPipelineRegularBundle HumaDutPipelineLoadCsr HumaDutPipelineSeipContinuous.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutLoadCore HumaDutParcels.
Import Bus LoadLogic.
From Huma Require Import HumaDutEffects HumaDutPriority HumaDutReadTrace HumaDutLoadDecode
  HumaDutLoadFetch HumaDutFetchLine HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0
  HumaDutFence HumaDutWalkTrace HumaDutWalkPorts HumaDutEdgeRetire HumaDutRetire.
Import WalkPorts.
From Huma Require Import HumaDutPipelineLoadFlushPorts HumaDutPipelineWidth HumaDutPipelineWalkContract HumaDutPipelineZicsrWalk HumaDutPipelineWalkReport.
From Huma Require Import HumaDutPipelineLoadAccess HumaDutPipelineZicsrPermit HumaDutPipelineReturnPermit HumaDutPipelineWfiPermit HumaDutPipelineSfencePermit HumaDutPipelineFenceExact HumaDutCsrPathRequest HumaDutFenceNextFetch HumaDutPipelineDomain HumaDutPipelineSystemExclude HumaDutPipelineSystemGates.
From Huma Require Import HumaDutPipelineDataEffective HumaDutPipelineWalkRequest HumaDutLdStep HumaDutFaultFetch HumaDutReadRoute HumaDutLoadAddress.
From Huma Require Import HumaDutPipelineBranchBefore.
From Huma Require Import HumaDutPipelineBranchLow.
From Huma Require Import HumaDutPipelineAccess.
From Huma Require Import HumaDutSharedIssue HumaDutGprOriginCommit HumaDutPipelineSymmetry
 HumaDutPipelineBranchRoute HumaDutPipelineFlow HumaDutPipelineRegisterReference.
From Huma Require Import HumaDutPipelineBranchUnsigned.
From Huma Require Import HumaDutPipelineBranchConflict.
From Huma Require Import HumaDutNpcDeepRecord HumaDutNpcDeepRelay HumaDutNpcDeepLaunch
 HumaDutNpcNextBru HumaDutNpcNextCond HumaDutNpcNextMux HumaDutPipelineBranchChoice HumaDutNpc.
From Huma Require Import HumaDutMatchReplay HumaDutNpcDeepVector HumaDutNpcDeepAgree HumaDutPipelineAdjacentControl HumaDutNpcDeepJalRecOperands
 HumaDutNpcDeepRob HumaDutNpcDeepDecision HumaDutNpcDeepRaw HumaDutNpcDeepInverse HumaDutNpcDeepIqPull
 HumaDutNpcDeepSrcIssue HumaDutNpcNextImm HumaDutNpcNextField HumaDutPipelineBranchOwner
 HumaDutWbRobRetained HumaDutWbRobOrdinary HumaDutStqFastTypeLink HumaDutStqWrite
 HumaDutMatchExtract HumaDutPclenSharedNext HumaDutFrontTranslation HumaDutPipelineBranchFault.
From Huma Require Import HumaDutNpcNextHistory.
Module PipelineBranchBundle.
Import Bus.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.
Hypothesis B:PipelineBranch.supported x.
Lemma quiet:word old 89879=0.
Proof.
 destruct (Z.eq_dec (word old 89879) 0) as [Z|W];[exact Z|].
 pose proof (proj2 (PipelineRegular.classify _ _ _ _ L E N0 T (or_intror (or_introl B)) W)) as K.
 pose proof (StqFastTypeStore.load_opcode _ K) as O. fold i x in O.
 destruct (proj1 B) as [U|[U|U]];congruence.
Qed.
Definition different:=(x mod 128=99 /\ bitSlice x 15 20<>bitSlice x 20 25) \/
 (x mod 128=103 /\ bitSlice x 15 20<>0).
Lemma depends:PipelineRetirement.independent env s j=false <-> different.
Proof.
 unfold PipelineRetirement.independent,different;cbv zeta. fold i x.
 destruct (proj1 B) as [O|[O|O]];rewrite O.
 - match goal with |- _ <-> ?P => change ((bitSlice x 15 20=?bitSlice x 20 25)=false <-> P) end. rewrite Z.eqb_neq. intuition discriminate.
 - match goal with |- _ <-> ?P => change ((bitSlice x 15 20=?0)=false <-> P) end. rewrite Z.eqb_neq. intuition discriminate.
 - match goal with |- _ <-> ?P => change (true=false <-> P) end. intuition discriminate.
Qed.
Definition sensitive:=(x mod 128=99 /\ ~PipelineBranchUnsigned.fixed x /\
 PipelineRegisterReference.version old j i x true<>PipelineRegisterReference.version old j i x false) \/
 (x mod 128=103 /\ bitSlice x 15 20<>0).
Let pc:=Capture.prior old i HumaDutSlotsBank0.pc HumaDutCapture0.pc_in.
Let imm:=NpcNextImm.immediate x.
Definition issued (d:State) l:=
 if x mod 128=?99 then
    imm mod 2^32=4 \/
    NpcNextCond.condition (LoadHistory.funct3 x) (NpcDeepRelay.x d l) (NpcDeepRelay.y d l)=
       PipelineBranchBefore.jumps env s j
 else (NpcDeepRelay.x d l+imm) mod 2^32 / 2=
      (PipelineBranchBefore.operand env s j false+imm) mod 2^32 / 2.
Lemma relative (a b:bool):
 (if a then (pc+imm) mod 2^32 else (pc+4) mod 2^32)=
 (if b then (imm+pc) mod 2^32 else (pc+4) mod 2^32) <->
 imm mod 2^32=4 \/ a=b.
Proof.
 assert (R:(imm+pc) mod 2^32=(4+pc) mod 2^32 <-> imm mod 2^32=4).
 { change 4 with (4 mod 2^32) at 2.
   split;intro V.
   - replace imm with (imm+pc-pc) by lia. rewrite <-Zminus_mod_idemp_l,V,Zminus_mod_idemp_l.
     replace (4+pc-pc) with 4 by lia. reflexivity.
   - now rewrite <-Zplus_mod_idemp_l,V,Zplus_mod_idemp_l. }
 rewrite (Z.add_comm pc imm),(Z.add_comm pc 4).
 destruct a,b;[tauto|rewrite R;intuition discriminate|split;[intro H;left;apply R;now symmetry|intros [H|H];[symmetry;apply R;exact H|discriminate]]|tauto].
Qed.
Lemma issue k l:sensitive -> NpcDeepRecord.source s j old i (S k) l ->
 (PipelineBranchBefore.target env s j <-> issued (fst(s k)) l).
Proof.
 intros Sens O. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i P (or_intror (FrontRetired.history _ _ _ _ P N)))) as X.
 fold x in X.
 pose proof (proj2 (PipelineBranch.classify _ _ _ _ L E N T ltac:(fold i;rewrite X;exact (proj1 B)))) as Ctrl.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (proj2 (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O)) as Bound.
 destruct (NpcDeepRecord.retired _ _ _ _ _ _ _ L E Ctrl O) as (_&_&Code&F&R).
 destruct F as (Op&Src&Fn&Imm&Addr&Short&A&Y&_).
 pose proof (FrontRetired.history _ _ _ _ P N) as Hist.
 pose proof (NpcDeepJalRecOperands.unchanged _ _ _ _ _ _ L E Ctrl (or_intror Hist)
   (FrontRetired.recovered _ _ _ _ i P Hist) O) as Keep.
 destruct (NpcDeepAgree.selected _ _ _ _ _ k l P I ltac:(lia)
   (PipelineAdjacentControl.issued _ _ _ _ _ _ _ L I E Ctrl O (proj2 (SharedIssue.derive _ _ _ _ P Hist)) Keep)) as [PC Len].
 pose proof (FrontRetired.active _ _ _ _ L E Hist) as Act.
 destruct (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i P Act)) as [a Known].
 assert (Fixed:PclenSharedNext.fallback env s j i) by (unfold PclenSharedNext.fallback;fold i in Known;rewrite Known;exact Logic.I).
 fold i in Len,PC.
 rewrite (NpcDeepAgree.length32 _ _ _ _ i P I Fixed) in Len.
 assert (Legal:NpcDeepVector.legal (MatchReplay.dispatched s j i mod 128)) by (rewrite X;exact (proj1 B)).
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T Legal O) as (t&m&_&Path&Run&Z&_&Ty).
 fold i in Z,Ty. rewrite X in Ty.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (NpcDeepIqPull.trace _ _ _ _ _ _ _ Lk (fun u (Q:(S t<=u<k)%nat)=>Run u ltac:(lia)) Path) as Pull.
 pose proof (NpcDeepSrcIssue.trace _ _ _ _ _ _ _ Lk (fun u (Q:(S t<=u<k)%nat)=>Run u ltac:(lia)) Path) as Source.
 change (NpcDeepInverse.branch (StqFastTypeLink.kind (WbRobOrdinary.packet s t m))=true ->
    NpcDeepIqPull.fields (fst(s k)) l (WbRobOrdinary.packet s t m)) in Pull.
 destruct (NpcDeepRob.decoded _ _ _ _ _ L I E Ctrl) as (Ins&Tag&_&_&Off&Fun).
 rewrite Ins in Off,Fun. fold i in Off,Fun,Tag. unfold NpcDeepRob.packet in Tag,Off,Fun.
 fold x in Off,Fun. rewrite <-Z in Pull,Ty.
 change (NpcDeepInverse.branch (Npc.ty (fst(s j)) i)=true) in Ctrl. rewrite Tag in Ctrl.
 destruct (Pull Ctrl) as (Test&Dis&Func&_).
 unfold NpcDeepDecision.is_branch in Test. rewrite Ty in Test. rewrite Off in Dis.
 destruct (NpcDeepRob.classify _ _ (proj1 B) eq_refl (proj2 B)) as (_&Jalr&_&Eq).
 rewrite <-Eq in Dis. fold imm in Dis.
 unfold PipelineBranchBefore.target,PipelineBranchBefore.destination,PipelineBranchChoice.dest.
 fold i old x pc. fold i old in R. rewrite R. unfold NpcNextBru.result,issued. cbv zeta.
 rewrite Op,Src,Fn,Imm,Addr,Short,A,Y,PC,Len,Dis. fold pc imm.
 unfold NpcNextField.jalr in Jalr. rewrite <-Jalr.
 destruct (proj1 B) as [Br|[Jr|Ja]].
 - rewrite Br in Test |- *. destruct Code as [Code|Code];rewrite Code in Test;[discriminate|].
   rewrite Code,Func,(Fun Br). apply relative.
 - rewrite Jr in Test,Ty |- *. destruct Code as [Code|Code];rewrite Code in Test;[|discriminate].
   change (StqFastTypeLink.kind (WbRobOrdinary.packet s t m)=1 \/ StqFastTypeLink.kind (WbRobOrdinary.packet s t m)=2 ->
    NpcDeepRelay.src (fst(s k)) l=(StqFastTypeLink.kind (WbRobOrdinary.packet s t m)=?2)) in Source.
   rewrite <-Z,Ty in Source. rewrite Code,(Source (or_intror eq_refl)).
   assert (Go:PipelineBranchBefore.jumps env s j=true).
   { unfold PipelineBranchBefore.jumps,PipelineBranchChoice.taken,PipelineBranchFault.decision.
     fold i x. rewrite Jr in Jalr. symmetry in Jalr;apply Z.eqb_eq in Jalr. rewrite <-Jalr. reflexivity. }
   rewrite Go. cbn [andb orb Z.eqb Pos.eqb NpcDeepRaw.classify]. unfold NpcNextMux.even. lia.
 - destruct Sens as [[U _]|[U _]];congruence.
Qed.
Lemma direction k l:x mod 128=99 ->
 NpcNextCond.condition (LoadHistory.funct3 x) (NpcDeepRelay.x (fst(s k)) l) (NpcDeepRelay.y (fst(s k)) l)=
   PipelineBranchBefore.jumps env s j ->
 PipelineBranchConflict.same s j i x k l.
Proof.
 intro Br. unfold PipelineBranchConflict.same. cbv zeta. rewrite Br.
 change (NpcNextCond.condition (LoadHistory.funct3 x) (NpcDeepRelay.x (fst(s k)) l) (NpcDeepRelay.y (fst(s k)) l)=
     PipelineBranchChoice.taken (PipelineBranchBefore.operand env s j false) (PipelineBranchBefore.operand env s j true) x ->
    NpcDeepDecision.test (LoadHistory.funct3 x) (NpcDeepRelay.x (fst(s k)) l) (NpcDeepRelay.y (fst(s k)) l)=
    NpcDeepDecision.test (LoadHistory.funct3 x) (PipelineBranchBefore.operand env s j false) (PipelineBranchBefore.operand env s j true)).
 pose proof (proj1 (proj2 B) ltac:(rewrite Br;reflexivity)) as [F G].
 assert (R:0<=LoadHistory.funct3 x<8) by exact (bitSlice_bounds 12 15 x).
 assert (O:LoadHistory.opcode x=99).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact Br. }
 unfold PipelineBranchChoice.taken,PipelineBranchFault.decision,LoadHistory.key. rewrite O,!NpcNextHistory.ge.
 assert (Q:LoadHistory.funct3 x=0 \/ LoadHistory.funct3 x=1 \/ LoadHistory.funct3 x=4 \/
    LoadHistory.funct3 x=5 \/ LoadHistory.funct3 x=6 \/ LoadHistory.funct3 x=7) by lia.
 generalize (NpcDeepRelay.x (fst(s k)) l) (NpcDeepRelay.y (fst(s k)) l) (PipelineBranchBefore.operand env s j false) (PipelineBranchBefore.operand env s j true). intros u v y z.
 destruct Q as [->|[->|[->|[->|[->| ->]]]]];
   match goal with |- context[Z.lor (Z.shiftl ?f 12) 99] => let k0:=eval vm_compute in (Z.lor (Z.shiftl f 12) 99) in change (Z.lor (Z.shiftl f 12) 99) with k0 end; cbn [NpcDeepDecision.test NpcNextCond.condition Z.eqb Pos.eqb andb orb negb];
   rewrite ?andb_true_r;intro Eq;try exact Eq;apply (f_equal negb) in Eq;now rewrite !negb_involutive in Eq.
Qed.
(* The discarded JALR bit allows exactly two adjacent base residues. *)
Lemma jalr_delta a b c:
 (a+c) mod 2^32 / 2=(b+c) mod 2^32 / 2 <->
 (a-b+(b+c) mod 2) mod 2^32<2.
Proof.
 set (u:=(a+c) mod 2^32). set (v:=(b+c) mod 2^32).
 assert (Delta:(a-b+(b+c) mod 2) mod 2^32=(u-v+v mod 2) mod 2^32).
 { unfold u,v.
   replace (a-b) with (a+c-(b+c)) by lia.
   rewrite <-Zplus_mod_idemp_l,(Zminus_mod (a+c) (b+c) (2^32)),Zplus_mod_idemp_l.
   now rewrite PipelineBranchLow.low2. }
 rewrite Delta.
 assert (U:0<=u<2^32) by (apply Z.mod_pos_bound;lia).
 assert (V:0<=v<2^32) by (apply Z.mod_pos_bound;lia).
 pose proof (Z.div_mod u 2 ltac:(lia)). pose proof (Z.div_mod v 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound u 2 ltac:(lia)). pose proof (Z.mod_pos_bound v 2 ltac:(lia)).
 pose proof (Z.div_mod (u-v+v mod 2) (2^32) ltac:(lia)).
 pose proof (Z.mod_pos_bound (u-v+v mod 2) (2^32) ltac:(lia)).
 lia.
Qed.
Definition effect:=
 if x mod 128=?99 then imm mod 2^32=4 else
 forall k l,NpcDeepRecord.source s j old i (S k) l ->
  let base:=PipelineBranchBefore.operand env s j false in
  (NpcDeepRelay.x (fst(s k)) l-base+(base+imm) mod 2) mod 2^32<2.
Lemma affected:sensitive -> PipelineBranchConflict.collision s j i ->
 (PipelineBranchBefore.target env s j <-> effect).
Proof.
 intros V (t&m&l&k&b&p&n&z&_&[O _]&_&_&_&_&_&_&_&_&Diff).
 unfold effect. destruct (Z.eqb_spec (x mod 128) 99) as [Br|Jr].
 - rewrite (issue k l V O). unfold issued. rewrite Br. split;[|now left].
   intros [U|U];[exact U|exfalso;apply Diff;exact (direction _ _ Br U)].
 - split.
   + intros H u r Src. pose proof (proj1 (issue u r V Src) H) as D.
     apply jalr_delta. unfold issued in D. now rewrite (proj2 (Z.eqb_neq _ _) Jr) in D.
   + intro H. apply (proj2 (issue k l V O)). unfold issued.
     rewrite (proj2 (Z.eqb_neq _ _) Jr). apply jalr_delta. exact (H k l O).
Qed.
Definition check:=sensitive -> PipelineBranchConflict.collision s j i -> effect.
Lemma recover:check -> sensitive -> PipelineBranchConflict.collision s j i -> PipelineBranchBefore.target env s j.
Proof. intros H V C. exact (proj2 (affected V C) (H V C)). Qed.
Lemma restrict:PipelineFiltered.branch env s j -> check.
Proof.
 intros H V C. apply (proj1 (affected V C)). apply (H (PipelineBranchConflict.original _ _ _ C)). apply depends.
 destruct V as [[O [_ D]]|J];[left;split;[exact O|]|now right].
 intro Eq. exact (D (PipelineSymmetry.same _ _ _ _ Eq)).
Qed.
Lemma filtered (A:CsrIrq.arbitration old st):PipelineFiltered.branch env s j <-> check.
Proof.
 split;[exact restrict|]. intros H C D. apply depends in D.
 pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
 pose proof (proj1 (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A)) as P.
 destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 quiet I B) P) as [Ft Al].
 pose proof (PipelineBranchRecords.clear _ _ _ _ L E N0 quiet I B Ft Al) as Clear.
 apply (proj1 (PipelineFiltered.branch_pc _ _ _ _ L E N0 T I A quiet B)).
 apply (proj1 (PipelineBranchIndependent.port _ _ _ _ L E N0 B quiet I P)).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (GprOriginCommit.dispatched _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E
     (SharedIssue.consistent _ _ _ _ i Prev (or_intror (FrontRetired.history _ _ _ _ Prev N)))) as X.
 fold x in X.
 destruct (PipelineBranchConflict.decide s j i) as [Hit|No].
 2: { rewrite <-X in B. exact (PipelineFlow.next _ _ _ _ L E
      (PipelineBranchConflict.route _ _ _ _ L E N0 Clear B No)). }
 assert (Use:sensitive -> PhysicalEvent.passes st 24).
 { intro V. apply (proj2 (PipelineBranchIndependent.port _ _ _ _ L E N0 B quiet I P)).
   apply (proj2 (PipelineFiltered.branch_pc _ _ _ _ L E N0 T I A quiet B)).
   exact (recover H V Hit). }
 destruct D as [[O D]|J];[|exact (Use (or_intror J))].
 assert (Easy:PipelineBranchUnsigned.fixed x \/
   PipelineRegisterReference.version old j i x true=PipelineRegisterReference.version old j i x false \/ sensitive).
 { destruct (PipelineBranchUnsigned.decide x) as [U|U];[now left|].
   destruct (PipelineSymmetry.pair_dec (PipelineRegisterReference.version old j i x true)
   (PipelineRegisterReference.version old j i x false)) as [Eq|Ne].
   - right;now left.
   - right;right;left. exact (conj O (conj U Ne)). }
 assert (R:(PipelineBranchUnsigned.fixed x \/ PipelineRegisterReference.version old j i x true=PipelineRegisterReference.version old j i x false) \/ sensitive) by tauto.
 destruct R as [Case|Y];[|exact (Use Y)].
 rewrite <-X in B,O,Case.
 destruct Case as [U|Eq].
 { exact (PipelineFlow.next _ _ _ _ L E
    (PipelineBranchUnsigned.route _ _ _ _ L E N Clear B O U)). }
 exact (PipelineFlow.next _ _ _ _ L E
    (PipelineBranchRoute.alias _ _ _ _ L E N Clear B (conj O Eq))).
Qed.
Definition ready:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ PipelineBranchLow.aligned env s j.
Lemma access:CsrIrq.arbitration old st <-> ready.
Proof.
 split.
 - intro A. pose proof (proj1 (PipelineIrqAdmits.exact _)
      (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A))) as M.
   exact (conj M (proj1 (PipelineAccess.branch _ _ _ _ L E N0 T M B) A)).
 - intros [M D]. exact (proj2 (PipelineAccess.branch _ _ _ _ L E N0 T M B) D).
Qed.
Definition checks:=
 (PipelineRegularBundle.ports s j <-> ready /\ check) /\
 (CsrIrq.arbitration old st ->
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>24%nat -> PhysicalEvent.passes st n) /\
   (PhysicalEvent.passes st 24 <-> check) /\
   (PhysicalEvent.passes st 24 <-> PipelineBranchBefore.target env s j) /\
   ((~sensitive \/ ~PipelineBranchConflict.collision s j i \/ (j<20)%nat) ->
    PipelineRegularBundle.ports s j)).
Theorem individual:checks.
Proof.
 assert (Z:CsrIrq.arbitration old st ->
   (PipelineRegularBundle.ports s j <-> check) /\
   (PhysicalEvent.passes st 24 <-> PipelineBranchBefore.target env s j) /\
   (forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> n<>24%nat -> PhysicalEvent.passes st n)).
 { intro A. pose proof (proj1 (IrqExact.presence_iff _ _ _ _ _ L E) (proj1 A)) as I.
   destruct (proj2 (PipelineTrapEvent.arbitration _ _ _ _ L E) A) as [P R].
   pose proof (PipelineFiltered.branch_pc _ _ _ _ L E N0 T I A quiet B) as PC.
   pose proof (PipelineRegularBundle.branch _ _ _ _ L E N0 A quiet B) as U.
   split.
   - rewrite U,<-(filtered A). split.
     + intros H C _. exact (proj1 PC (H C)).
     + intros H C. destruct (PipelineRetirement.independent env s j) eqn:D.
       * exact (PipelineBranchIndependent.target _ _ _ _ L E N0 B quiet I P D).
       * exact (proj2 PC (H C D)).
   - split;[exact (iff_trans (PipelineBranchIndependent.port _ _ _ _ L E N0 B quiet I P) PC)|].
     intros n Y X. destruct (Nat.eq_dec n 25) as [->|W];[exact P|].
     destruct (Nat.eq_dec n 26) as [->|U0];[exact R|].
     destruct (proj1 (PipelineBruBusyFault.port _ _ _ _ L E N0 quiet I B) P) as [Ft Al].
     exact (proj2 (PipelineTranslatedBranch.facts _ _ _ _ L E N0 quiet I B Ft Al) n ltac:(lia)). }
 split.
 - rewrite <-access. split.
   + intro U. pose proof (PipelineRegularBundle.arbitration _ _ _ _ L E U) as A.
     exact (conj A (proj1 (proj1 (Z A)) U)).
   + intros [A D]. exact (proj2 (proj1 (Z A)) D).
 - intro A. destruct (Z A) as [U [PC Other]]. split;[exact Other|].
   split.
   + rewrite PC. split;[intros Y V C;exact (proj1 (affected V C) Y)|].
     intro H. exact (proj1 PC (proj2 U H 24%nat ltac:(lia))).
   + split;[exact PC|]. rewrite U. intros V S0 C.
     destruct V as [X|[X|X]];try contradiction.
     exfalso. exact (PipelineImpact.first _ _ _ X (PipelineConsumer.control _ _ _ _ L N0
        (PipelineBruBusyWitness.refine_collision _ _ _ _ L E N0 (PipelineBranchConflict.original _ _ _ C)))).
Qed.
End Trace.
End PipelineBranchBundle.
