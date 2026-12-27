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
Module PipelineStoreFault.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Lemma ordinary : word old 89879=0 -> IrqWinner.admits old ->
 (PhysicalEvent.passes st 25 <-> word st 99521=0).
Proof.
 intros F I.
 pose proof (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as Q.
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 split.
 - intro P. destruct (Z.eq_dec (word st 99521) 0) as [Z|N];[exact Z|].
   exfalso. refine (PipelineAlignment.port e st J (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) N _ P).
   unfold flag,st. rewrite (NpcEvent.captured _ _ _ _ L). fold old.
   exact (eq_trans (ReadRoute.bit_value d old _ _ (proj2 (CsrIrq.actual d old H))) Q).
 - intro Z. apply (PhysicalEvent.trace _ _ _ _ L);[|lia].
   intros _. apply (CsrIrq.event _ _ _ _ L). split.
   + exact (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I).
   + intro. unfold LdEnable.trap in Q. apply orb_false_iff in Q as [_ W].
     fold st old. unfold flag. rewrite Z. exact W.
Qed.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis B:PipelineDirect.entry old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Hypothesis D:StqStaMode.direct old=true.
Theorem port : PhysicalEvent.passes st 25 <-> FaultData.aligned st.
Proof.
 rewrite (ordinary (proj1 B) (proj1 (proj2 B))).
 exact (PipelineDirect.store_fault _ _ _ _ L E N B K D).
Qed.
Theorem checker : PipelineStore.inputs env s j i x ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intro U. split.
 - intro A. assert (Y:FaultData.aligned st).
   { apply (proj1 port). unfold PhysicalChecker.checked in A.
     apply Forall_concat in A. exact (proj1 (Forall_nth _ _) A 25%nat [] ltac:(vm_compute;lia)). }
   exact (conj Y (proj1 (PipelineDirect.store _ _ _ _ L E N B K U D Y) A)).
 - intros [Y P]. exact (proj2 (PipelineDirect.store _ _ _ _ L E N B K U D Y) P).
Qed.
End Run.
End PipelineStoreFault.
