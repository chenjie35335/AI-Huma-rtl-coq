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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutSequential.

From Huma Require Import HumaDutPipelineWidth HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA HumaDutStqFastTypeStore HumaDutIrqWinner HumaDutOrdinaryEntry.

From Huma Require Import HumaDutLoadDecode.

From Huma Require Import HumaDutPipelineLoadPorts.
From Huma Require Import HumaDutNormalBank HumaDutPipelinePassive HumaDutPipelineLoadReport HumaDutCsrPathExact.
Module PipelineLoadCsr.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Lemma common:PipelineLoadReport.safe env s j -> NormalBank.common old st i (Sequential.fetch env s j i).
Proof.
 intros (V&A&D). destruct (PipelineWidth.instruction _ _ _ _ L N E) as [M R].
 pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K V A D)) as W.
 unfold LoadDecode.enabled in W. apply andb_prop in W as [U _]. apply andb_prop in U as [Y _].
 pose proof (StqFastTypeStore.load_opcode _ K) as B. fold i x in R. rewrite R in B.
 split;[exact (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I))|].
 split;[exact F|]. split;[lia|]. split;[lia|].
 exact (conj (PipelineLoadPorts.arbitration _ _ _ _ L E N F I K V A D) (conj Y M)).
Qed.
Theorem bank n:PipelineLoadReport.safe env s j -> (26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof. intros S0 H. exact (PipelinePassive.exact_bank _ _ _ _ L E (common S0) n H). Qed.
Definition ordinary n:=(n<2 \/ 12<=n<=18 \/ 21<=n<=66)%nat.
Lemma all n:PipelineLoadReport.safe env s j -> ordinary n ->
 (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i) -> PhysicalEvent.passes st n.
Proof.
 intros S0 T M. unfold ordinary in T.
 destruct (lt_dec n 2) as [B|B];[exact (NormalBank.parcels _ _ _ _ L (common S0) n B)|].
 destruct (lt_dec n 17) as [U|U];[exact (NormalBank.fences _ _ _ _ L E (common S0) n ltac:(lia))|].
 destruct (lt_dec n 26) as [A|A].
 { exact (proj2 (PipelineLoadReport.priority _ _ _ _ L E N F I K) S0 n ltac:(lia)). }
 destruct (le_dec n 61) as [C|C].
 - exact (proj2 (bank n S0 ltac:(lia)) M).
 - exact (PipelineWidth.sources _ _ _ _ L N n ltac:(lia)).
Qed.
Definition ports:=forall n,ordinary n -> PhysicalEvent.passes st n.
Theorem priority:ports <-> PipelineLoadReport.safe env s j /\ CsrPathExact.required env s j i.
Proof.
 split.
 - intro R. assert (S0:PipelineLoadReport.safe env s j).
   { apply (proj1 (PipelineLoadReport.priority _ _ _ _ L E N F I K)).
     intros n T. apply R. unfold ordinary. lia. }
   split;[exact S0|]. exact (proj1 (bank 37%nat S0 ltac:(lia))
    (R 37%nat ltac:(unfold ordinary;lia)) (or_introl eq_refl)).
 - intros [W M] n T. exact (all _ W T (fun _=>M)).
Qed.
End Report.
End PipelineLoadCsr.
