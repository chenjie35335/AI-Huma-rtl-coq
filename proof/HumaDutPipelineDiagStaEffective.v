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
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutBus.
From Huma Require Import HumaDutSlots HumaDutPriority HumaDutEdge.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA HumaDutPipelinePulseEvidence HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineDataEffective HumaDutStqDataVersion HumaDutStqFastTypeQBPayloadAge.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutAddMove HumaDutNpcDeepStaTlbPrfMux.
From Huma Require Import HumaDutNpcDeepStaTlbOperand HumaDutStqStaReg HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbDispValue HumaDutNpcDeepStaTlbDispDecode HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineWakeFind HumaDutRobDonePhysical HumaDutStqFastTypeQBWidthHistory.
From Huma Require Import HumaDutPipelineStoreBoth HumaDutPipelinePulseRetire HumaDutPipelinePulseFinal.
From Huma Require Import HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepStaTlbRsNames HumaDutCsrPathIqRs1.
From Huma Require Import HumaDutPipelineSyncDrive HumaDutPipelineSyncOpcode HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQValid HumaDutWbRobGeneration.
From Huma Require Import HumaDutPipelineTrapDiag HumaDutPipelineTrapStepRecords HumaDutPipelineDiagStaRead.
From Huma Require Import HumaDutPipelineDiagStaVa HumaDutStqStaStage HumaDutNpcDeepStaTlbRsIndex.
From Huma Require Import HumaDutPipelineRegisterVersion HumaDutStqFastTypeAmoSlots HumaDutNpcDeepStaTlbDispSent.
From Huma Require Import HumaDutNpcDeepStaTlbDispHistory HumaDutCsrPathFlow HumaDutNpcDeepStaTlbOnce.
From Huma Require Import HumaDutPipelineDiagStaAge HumaDutPipelineDiagStaPrior HumaDutPipelineDiagStaWriter.
From Huma Require Import HumaDutPipelineSyncClass HumaDutPipelineSyncSelected HumaDutCsrPathCompletion.
From Huma Require Import HumaDutPipelineSyncDirection.
From Huma Require Import HumaDutStqStaFields HumaDutPipelinePulseEvidence HumaDutLoadHistory.
Import Frame Bus.
Module PipelineDiagStaEffective.
Import Bus StqFastTypeQBPayloadAge PipelineSyncDrive PipelineWakeFind.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=RobPhysical.index old i.
Let base:=AddMove.version old j i x.
Definition route t b m l :=
 WbRobGeneration.origin env s j n t b /\ (S m<j)%nat /\ StqStaStage.member_port l /\
 StqFastTypeQBWidthHistory.routed env s m l t b /\ StqFastTypeQOrigin.kind (fst(s(S t))) b=6.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Y:CsrIrq.synchronous old=true.
Hypothesis Page:word old 89888=16.
Let P:=DutEdge.previous _ _ _ _ L.
Lemma actual :exists t b m l,route t b m l /\ PipelineTrapDiag.written env s j=Some (NpcDeepStaTlbOperand.total s m l).
Proof.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (Pg:PipelineTrapStepRecords.page s j) by (left;exact Page).
 destruct (PipelineSyncSelected.last _ _ _ _ L E N Y Pg) as (t&b&p&w&O&Time&Bounds&F&Written&Silent).
 fold old i n in O,F.
 assert (B:(10<=w<13)%nat).
 { pose proof (proj1 (PipelineSyncDirection.port _ _ _ _ _ _ n _ _ L E N Y Pg eq_refl O Time Bounds F)) as R.
   fold old in R. destruct (lt_dec w 10);[specialize (R l);lia|lia]. }
 unfold PipelineSyncDrive.fires in F. rewrite (proj2 (Nat.ltb_ge _ _) (proj1 B)) in F.
 set (h:=(w-10)%nat) in F. assert (H:(h<3)%nat) by (unfold h;lia).
 pose proof (PipelineSyncClass.store_result _ _ _ _ _ _ _ _ _ P NA O Time H F) as Kind.
 pose proof (MatchPath.earlier _ _ _ _ p P ltac:(lia)) as D.
 destruct (PipelineDiagStaAge.generation _ _ _ _ _ _ _ _ _ P NA O Time H F) as (Q&G&Pending).
 set (q:=StqFastTypeQValid.target (fst(s p)) h) in *.
 destruct (PipelineDiagStaPrior.before _ _ _ _ _ _ _ D Q G Pending) as (u&l&U&X).
 destruct u as [|m];[lia|].
 destruct (NpcDeepStaTlbOnce.launched _ _ _ _ _ _ _ D ltac:(intros a z Z;apply NA;lia) Q G m l ltac:(lia) X) as (Port&[Reset Advance]&u&Eq&Rt).
 injection Eq as Eq. subst u. exists t,b,m,l.
 split;[refine (conj O (conj _ (conj Port (conj Rt Kind))));lia|].
 pose proof (PipelineDiagStaVa.stable _ _ _ _ _ _ _ _ _ P NA O Time Q (proj1(proj2 G)) (fun a Z=>proj2(proj2(proj2(proj2 G) a ltac:(lia))) ltac:(lia)) (S m) l ltac:(lia) X p ltac:(lia)) as Stable.
 rewrite Written,(PipelineDiagStaWriter.port _ _ B). fold h. rewrite (PipelineDiagStaRead.payload _ _ _ _ _ D H). fold q. rewrite Stable.
 unfold StqStaReplay.va. cbn [StqStaReplay.replay]. rewrite Reset,Advance. reflexivity.
Qed.

Import StqFastTypeAmoSlots CsrPathFlow.
Lemma data t b m l : route t b m l ->
 StqStaReg.sent (fst(s m)) l StqStaReg.disp=NpcDeepStaTlbDispDecode.displacement x mod 2^32 /\
 NpcDeepStaTlbPrfMux.index (fst(s m)) l=snd base /\
 NpcDeepStaTlbPrfMux.enable (fst(s m)) l=1.
Proof.
 intros (O&M&Port&R&Kind).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 pose proof (proj1 (proj1 A)) as J.
 pose proof (MatchPath.earlier _ _ _ _ (S t) P ltac:(lia)) as T.
 pose proof (MatchPath.earlier _ _ _ _ m P ltac:(lia)) as D.
 pose proof (proj1 (proj2 O)) as Act. pose proof (proj1 Act) as I.
 pose proof (PipelineSyncOpcode.replay _ _ _ _ _ _ _ P O) as Eq.
 split.
 - destruct (Frame.at_edge _ _ _ _ T) as [d H]. unfold x,GprOrigin.source. fold old i n.
   rewrite (NpcDeepStaTlbDispHistory.field _ _ _ _ _ _ _ D Port R).
   rewrite (NpcDeepStaTlbDispValue.physical d _ _ H I),(latchR _ _ _ _ _ Imm T I),Eq.
   exact (NpcDeepStaTlbDispSent.sent _ _ _ _ _ T I Kind).
 - destruct (NpcDeepStaTlbRsIndex.address _ _ _ _ _ T Act Kind) as (r&u&W&Y0).
   destruct (NpcDeepStaTlbRsNames.value _ _ _ _ _ _ _ D I Port R Kind) as [Q G].
   split;[|exact G]. refine (eq_trans Q (eq_trans Y0 _)).
   unfold base,x,GprOrigin.source. fold old i n. rewrite Eq.
   exact (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ _ false L E N A W).
Qed.

Definition changed:=exists t b m l,route t b m l /\ PipelineTrapDiag.written env s j=Some (NpcDeepStaTlbOperand.total s m l) /\ 0<snd base<128 /\
 PipelinePulseEvidence.hit env s t (snd base) m /\
 NpcDeepLdIqNetworks.read (fst(s m)) (snd base)<>StqDataVersion.fetch s base.
Lemma opcode:LoadHistory.loads (LoadHistory.key x)=false.
Proof.
 assert (K:x mod 128=35) by exact (PipelineSyncOpcode.encoded _ _ _ _ false L N E Y Page).
 destruct (LoadHistory.loads _) eqn:Z;[|reflexivity].
 pose proof (StqFastTypeStore.load_opcode _ Z). congruence.
Qed.
Lemma written:~changed -> PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j).
Proof.
 intro No. destruct actual as (t&b&m&p&B&W).
 destruct (data _ _ _ _ B) as (Disp&Name&On).
 destruct B as (O&M&Port&Route&Kind).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 assert (Age:(S t<m)%nat) by (destruct Route as (r&_&_&Z);exact (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ Z))).
 rewrite W. unfold NpcDeepStaTlbOperand.total.
 rewrite Disp,(NpcDeepStaTlbPrfMux.source _ _ _ _ _ (MatchPath.earlier _ _ _ _ m P ltac:(lia)) Port).
 unfold NpcDeepStaTlbPrfMux.value_of,PipelineDataEffective.address. fold old i x base.
 rewrite On,Name,opcode,Z.add_mod_idemp_r by lia.
 assert (V:0<=NpcDeepStaTlbPrfMux.index (fst(s m)) p<128) by (exact (bitSlice_bounds 151 158 _)).
 rewrite Name in V. destruct (snd base=?0) eqn:Z.
 - unfold StqDataVersion.fetch. rewrite Z. reflexivity.
 - apply Z.eqb_neq in Z. assert (V0:0<snd base<128) by lia. clear V Z. rename V0 into V.
   destruct (Z.eq_dec (NpcDeepLdIqNetworks.read (fst(s m)) (snd base)) (StqDataVersion.fetch s base)) as [Eq|Ne].
   + cbn [orb Z.eqb]. now rewrite Eq.
   + exfalso. apply No. exists t,b,m,p.
     assert (Hit:PipelinePulseEvidence.hit env s t (snd base) m).
   { apply (PipelinePulseFinal.locate _ _ _ _ L N0 t (snd base) m ltac:(lia)).
     apply not_true_iff_false. intro C. exfalso. apply Ne.
     pose proof (PipelinePulseRetire.checked env s t (snd base) m C) as Read.
     assert (G:NpcDeepStaTlbBusyEffective.inputs env s t (snd base) m).
     { intros y w u H Y0. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
       - unfold stamp. destruct (u<?4)%nat;lia.
       - exact (Read y w u H Y0). }
          pose proof (proj1 (NpcDeepStaTlbRsNames.value _ _ _ _ _ _ _
       (MatchPath.earlier _ _ _ _ m P ltac:(lia)) (proj1 (proj1 (proj2 O))) Port Route Kind)) as Tag.
     assert (Y0:word (fst(s(S t))) (CsrPathIqRs1.ren b)=snd base) by exact (eq_trans (eq_sym Tag) Name).
     unfold base,AddMove.version in V,G,Y0 |- *. fold old i x.
     destruct (bitSlice x 15 20=?0) eqn:C0;[cbn in V;lia|]. apply Z.eqb_neq in C0.
     pose proof (bitSlice_bounds 15 20 x) as D0. change (0<=bitSlice x 15 20<32) in D0.
     exact (NpcDeepStaTlbBusyEffective.read init env s j i t b m (bitSlice x 15 20) p x L E
       (proj1 (Slots.on_trace _ _ _ _ L)) (StqFastTypeQNoA.plain _ _ _ _ L N0)
       A ltac:(lia) eq_refl Port Route Kind ltac:(lia) V Y0 G). }

   exact (conj (conj O (conj M (conj Port (conj Route Kind)))) (conj W (conj V (conj Hit Ne)))).
Qed.
End Trace.
End PipelineDiagStaEffective.

