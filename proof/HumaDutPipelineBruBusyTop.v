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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutCsrIrq HumaDutReadRoute.

From Huma Require Import HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutNpcEvent HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutPipelineAlignment HumaDutPipelineDirect HumaDutIrqWinner
 HumaDutIrqExact HumaDutLdEnable HumaDutOrdinaryEntry HumaDutStqFastTypeQNoA
 HumaDutStqProtocol HumaDutLoadHistory HumaDutStqStaMode HumaDutFaultData
 HumaDutGprOriginMatch HumaDutGprOrigin HumaDutPipelineStore HumaDutChecker HumaDutKnownMismatch.
From Huma Require Import HumaDutPipelineBruBusyMemory HumaDutPipelineBruBusyEcall
 HumaDutPipelineBruBusySystem HumaDutSeqFault HumaDutFaultVector HumaDutFaultFetch
 HumaDutLoadFetch HumaDutSequential HumaDutFetchLine HumaDutNpcFetch HumaDutPipelineBranch
 HumaDutPipelineWidth HumaDutPipelineStoreFault HumaDutPipelineBruBusyChecker
 HumaDutPipelineWalk HumaDutFaultPage HumaDutFetchValid HumaDutFrontRetired HumaDutFrontTranslation.
From Huma Require Import HumaDutPipelineBruBusyFault HumaDutPipelineFlow HumaDutCheckerOnly HumaDutCsrPathExact.
Module PipelineBruBusyTop.
Definition domain (env:nat->State) (s:nat->IFF) j :=
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 StqFastTypeQNoA.rv32im s (S j) /\ word old 89879=0 /\ IrqWinner.admits old /\
 PipelineBranch.supported x /\ PipelineBruBusyChecker.sources s j x /\
 (PipelineDirect.direct old \/ PipelineWalk.fetch env s j i).
Definition ready (env:nat->State) (s:nat->IFF) j :=
 let old:=fst(s j) in let i:=Slots.slot (env(S j)) in
 let x:=GprOriginMatch.insn (GprOrigin.source s j i) in
 StqFastTypeQNoA.rv32im s (S j) /\ word old 89879=0 /\ IrqWinner.admits old /\
 PipelineBranch.supported x /\ PipelineBruBusyChecker.sources s j x /\
 ~KnownMismatch.seip env s j i /\ word (fst(s(S j))) 215646=0 /\
 (PipelineDirect.direct old \/ (PipelineWalk.fetch env s j i /\ FetchValid.fault old i=false)).
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Theorem report : Priority.event (env j) (env(S j)) old i ->
 ready env s j -> PipelineFlow.report env s j i.
Proof.
 intros E (N0&F&I&B&D&SE&Al&M).
 assert (N:StqFastTypeQNoA.rv32im s j) by (intros u v H;apply N0;lia).
 assert (G:FrontTranslation.memory env s j /\ NpcFetch.fetched st=true).
 { destruct M as [Direct|[W Pg]].
   - split.
     + destruct Direct as [Bare|Machine].
       * exact (PipelineWalk.bypass _ _ _ _ L E N Bare).
       * exact (PipelineWalk.machine _ _ _ _ L E N Machine
          (fun A=>False_rect _ (PipelineBruBusyChecker.no_data _ _ _ B A))).
     + exact (PipelineDirect.fetched _ _ _ _ L (conj F (conj I Direct))).
   - pose proof (PipelineBruBusyChecker.translated _ _ _ _ L E N0 B W) as Tr.
     split;[exact Tr|].
     pose proof (DutEdge.previous _ _ _ _ L) as P.
     pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
     pose proof (FaultPage.accepted _ _ _ _ L E (proj2 (FrontTranslation.reduce _ _ _ _ L
        (or_intror (conj (or_intror R) Tr))))) as Ft. rewrite Pg in Ft. exact Ft. }
 destruct G as [Tr Fetch].
 pose proof (proj2 (PipelineBruBusyFault.clear _ _ _ _ L E N0 F I B) (conj Fetch Al)) as NoTrap.
 exact (conj (PipelineBruBusyChecker.route _ _ _ _ L E N0 (conj F (conj I NoTrap)) B D)
   (conj Tr (proj2 (KnownMismatch.seip_iff _ _ _ _) SE))).
Qed.
Theorem requirements : ready env s j -> CheckerOnly.requirements env s (S j).
Proof.
 intros R n Eq _. inversion Eq;subst n. cbv zeta. intros E _.
 right;right;right;right;left. exact (report E R).
Qed.
Theorem exact_ready : Priority.event (env j) (env(S j)) old i ->
 domain env s j -> (PhysicalChecker.checked st <-> ready env s j).
Proof.
 intros E (N&F&I&B&D&M). split.
 - intro A. refine (conj N (conj F (conj I (conj B (conj D _))))).
   destruct M as [Dir|W].
   + destruct (proj1 (PipelineBruBusyFault.direct _ _ _ _ L E N F I B D Dir) A) as [Al SE].
     exact (conj SE (conj Al (or_introl Dir))).
   + destruct (proj1 (PipelineBruBusyFault.walk _ _ _ _ L E N F I B D W) A) as [Pg [Al SE]].
     exact (conj SE (conj Al (or_intror (conj W Pg)))).
 - intro R. exact (CheckerOnly.check _ _ _ _ L (requirements R)).
Qed.
End Run.
End PipelineBruBusyTop.
