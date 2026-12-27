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
From Huma Require Import HumaDutPipelineDiagLoadRisk HumaDutPipelineDiagStaEffective HumaDutPipelineRecentPair
 HumaDutPipelineRecentValue HumaDutPipelineIntegerWbCross HumaDutPipelineLoadBase HumaDutWbRobRetained
 HumaDutPipelineRegisterReference HumaDutLdOwnerRead HumaDutStqFastHistory HumaDutWbRobCommit
 HumaDutStateNextLocal HumaDutNpcDeepLdIqVersion.
Module PipelineDiagStaRisk.
Import PipelineRegisterReference PipelineWakeFind WbRobRetained PipelineRecentPair.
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
Hypothesis Page:word old 89888=16.
Let v:=AddMove.version old j i x.
Definition risk:=PipelineDiagStaEffective.changed env s j /\
 PipelineRecentPair.pair s v=true /\ PipelineRecentValue.alternate s v mod 2^32<>StqDataVersion.fetch s v mod 2^32.
Lemma crossed:PipelineDiagStaEffective.changed env s j -> PipelineRecentPair.pair s v=true /\
 PipelineTrapDiag.written env s j=Some ((PipelineRecentValue.alternate s v+NpcDeepStaTlbDispDecode.displacement x) mod 2^32).
Proof.
 intros (h&m&a&l&Route&Written&NZ0&Hit&Diff).
 destruct (PipelineDiagStaEffective.data _ _ _ _ L E N0 h m a l Route) as (Imm&Index&On).
 destruct Route as (Orig&Time0&Port&Route&Kind).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P Orig)) as Alloc.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 assert (Early:(S h<a)%nat) by (destruct Route as (r&_&_&Z);exact (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ Z))).
 destruct Hit as (p0&z&r0&q0&[U1 [Z [StampEq StampTime]]]&Bounds&Bad&Pulse&_).
 pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S r0)))) q0)).
 pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 h m a false p0 d z Alloc ltac:(lia)
     NZ0 (conj U1 Z) Pulse Diff) as Cross.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L N0) as NA.
 assert (Power:DutTrace.signal (env (S p0)) reset_n_id 1 1).
 { destruct (lt_dec p0 h).
   - destruct Pulse as (_&_&_&_&_&H).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S(S p0)) L ltac:(lia))
       (proj1 (proj1 (H (S(S p0)) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E B NA Alloc (S p0) ltac:(lia)). }
 destruct (PipelineWakeFind.selected init env s (S j) h _ p0 d z L NA ltac:(lia) Power ltac:(lia) Pulse)
   as [Time1 [Hist _]].
 assert (Act:StqFastHistory.active s (stamp p0 z) (fst v)).
 { assert (Bound:(fst v<=j)%nat).
   { unfold v,AddMove.version. destruct (_=?0);[apply Nat.le_refl|apply StqDataVersion.bounded]. }
   intros r1 G. apply (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ r1 P ltac:(lia))).
   destruct (le_dec r1 h).
   - exact (StateNextLocal.nonzero_running _ _ _ _ _ (prefix _ _ _ _ (S r1) L ltac:(lia)) (proj1 (proj1 (Hist ltac:(lia) (S r1) ltac:(lia))))).
   - exact (NpcDeepLdIqVersion.power _ _ _ _ _ _ _ L E B NA Alloc r1 ltac:(lia)). }
 pose proof (PipelineDiagLoadRisk.needed s (stamp p0 z) a d v ltac:(lia) Act Cross) as Pair0.
 split;[exact Pair0|].
 pose proof (PipelineRecentValue.sampled s v (stamp p0 z) a d ltac:(lia) Act Cross Pair0) as Alt.
 rewrite Written. unfold NpcDeepStaTlbOperand.total.
 rewrite Imm,(NpcDeepStaTlbPrfMux.source _ _ _ _ _ (prefix _ _ _ _ a P ltac:(lia)) Port).
 unfold NpcDeepStaTlbPrfMux.value_of.
 rewrite Index,On. fold old i x base in NZ0 |- *.
 rewrite (proj2 (Z.eqb_neq base 0) ltac:(lia)),Z.add_mod_idemp_r by lia.
 change (Some ((NpcDeepLdIqNetworks.read (fst(s a)) (snd v)+NpcDeepStaTlbDispDecode.displacement x) mod 2^32)=
   Some ((PipelineRecentValue.alternate s v+NpcDeepStaTlbDispDecode.displacement x) mod 2^32)).
 now rewrite Alt.
Qed.
Lemma inject (a b:Z): Some a=Some b -> a=b. Proof. intros [=];assumption. Qed.
Theorem exact:PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j) <-> ~risk.
Proof.
 assert (Eq:PipelineDataEffective.address env s j=(operand+NpcDeepStaTlbDispDecode.displacement x) mod 2^32).
 { unfold PipelineDataEffective.address. fold old i x. assert (K:LoadHistory.loads (LoadHistory.key x)=false) by exact (PipelineDiagStaEffective.opcode _ _ _ _ L E N0 Y0 Page). now rewrite K. }
 split.
 - intros W (Ch&_&Diff). destruct (crossed Ch) as [_ A]. rewrite W,Eq in A. pose proof (inject _ _ A) as Z.
   apply Diff. apply (proj1 (PipelineLoadBase.cancel (PipelineRecentValue.alternate s v) operand (NpcDeepStaTlbDispDecode.displacement x) (2^32) ltac:(lia))). now symmetry.
 - intros No.
   destruct (PipelineTrapDiag.written env s j) as [u|] eqn:W.
   + destruct (Z.eq_dec u (PipelineDataEffective.address env s j)) as [->|Ne];[reflexivity|].
     rewrite <-W. apply (PipelineDiagStaEffective.written _ _ _ _ L E N0 Y0 Page).
     intro Ch. destruct (crossed Ch) as [Pair0 A]. rewrite W in A. pose proof (inject _ _ A) as V0.
     apply No. split;[exact Ch|]. split;[exact Pair0|].
     intro Same. apply Ne. rewrite Eq,V0. apply (proj2 (PipelineLoadBase.cancel (PipelineRecentValue.alternate s v) operand (NpcDeepStaTlbDispDecode.displacement x) (2^32) ltac:(lia))). exact Same.
   + rewrite <-W. apply (PipelineDiagStaEffective.written _ _ _ _ L E N0 Y0 Page).
     intro Ch. destruct (crossed Ch) as [_ A]. congruence.
Qed.
Theorem written:~risk -> PipelineTrapDiag.written env s j=Some (PipelineDataEffective.address env s j).
Proof. exact (proj2 exact). Qed.
End Report.
End PipelineDiagStaRisk.

