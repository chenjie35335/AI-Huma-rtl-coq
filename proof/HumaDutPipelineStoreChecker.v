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
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutFrontRetired HumaDutFrontTranslation HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA HumaDutIrqWinner.

From Huma Require Import HumaDutNormalBank HumaDutPipelineLoadReport HumaDutCsrPathExact.
From Huma Require Import HumaDutChecker HumaDutNpcDeepLdFlush.
From Huma Require Import HumaDutPipelineStoreReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreWindow HumaDutPipelineSv32Store HumaDutPipelineFetchReport
 HumaDutStqProtocol HumaDutStqFastTypeStore HumaDutPipelineWidth HumaDutOrdinaryEntry
 HumaDutFrame HumaDutLoadCore HumaDutNpcFetch HumaDutEdgeRetire HumaDutLoadDecode HumaDutSequential
 HumaDutPipelinePassive HumaDutPipelineWalk HumaDutPipelineLoadHazard HumaDutPipelineLoadGuarded.
From Huma Require Import HumaDutPipelineStoreFault HumaDutPipelineDirect HumaDutFaultData
 HumaDutKnownMismatch HumaDutStqStaMode HumaDutPipelineStoreResidency.
Module PipelineStoreChecker.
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
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Definition ready:=PipelineStoreReport.safe env s j /\ CsrPathExact.required env s j i.
Lemma common:PipelineStoreReport.safe env s j -> NormalBank.common old st i (Sequential.fetch env s j i).
Proof.
 intro S0.
 pose proof (PipelineFetchReport.clear25 _ _ _ _ L E F I
  (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) S0)) as C.
 destruct (proj1 (OrdinaryEntry.equivalent _ _ _ _ L E) C) as (T&X&Y&_).
 destruct (PipelineWidth.instruction _ _ _ _ L N E) as [H A].
 pose proof (StqFastTypeStore.store_opcode _ K) as O. fold i x in A. rewrite A in O.
 split;[exact T|]. split;[exact F|]. split;[lia|]. split;[lia|].
 destruct (proj1 (PipelineFetchReport.store25 _ _ _ _ L E N F I K) (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) S0)) as [V [B D]].
 split;[exact (PipelineStorePorts.arbitration _ _ _ _ L E N F I K V B D)|].
 split;[|exact H].
 destruct (Frame.at_edge _ _ _ _ L) as [d R].
 unfold LoadDecode.accepted,LoadLogic.flag. fold st in X,Y.
 rewrite X,(NpcFetch.normal_fetch d st R (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) X Y). reflexivity.
Qed.
Lemma necessary : PhysicalChecker.checked st -> ready.
Proof.
 intro C. assert (P:forall n,(n<71)%nat -> PhysicalEvent.passes st n).
 { intros n T. apply Forall_forall. intros p A. apply (proj1 (Forall_forall _ _) C p).
   apply in_concat. exists (nth n checker_ports []). split;[apply nth_In;exact T|exact A]. }
 pose proof (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) (P 25%nat ltac:(lia))) as S0.
 split;[exact S0|].
 exact (proj1 (PipelinePassive.exact_bank _ _ _ _ L E (common S0) 37%nat ltac:(lia))
  (P 37%nat ltac:(lia)) (or_introl eq_refl)).
Qed.
Theorem assemble :
 (ready -> PipelineStoreReport.ports s j /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> ready).
Proof.
 intro D. split;[exact necessary|]. intro A. destruct (D A) as [B W].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 exact (proj2 (CsrPathExact.all_ports _ _ _ _ L E (common (proj1 A))
   (fun n T=>B n ltac:(lia))
   (proj2 (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror R) W))))) (proj2 A)).
Qed.
Definition cases:=PipelineStoreWindow.quiet s j \/
 (bitSlice x 15 20=0 /\ bitSlice x 20 25=0).
Theorem checker:(ready -> cases /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> ready).
Proof.
 intro D. apply assemble. intro A. destruct (D A) as [C W].
 exact (conj (proj1 (proj2 (PipelineStoreWindow.all_modes _ _ _ _ L E F I K N0 C) (proj1 A))) W).
Qed.
Corollary bare:PipelineWalk.bare old -> cases -> (PhysicalChecker.checked st <-> ready).
Proof. intros B C. apply checker. intro. exact (conj C (PipelineWalk.bypass _ _ _ _ L E N B)). Qed.
Corollary walk:PipelineWalk.request env s j i x -> PipelineLoadHazard.clean env s j ->
 (PhysicalChecker.checked st <-> ready).
Proof.
 intros W C. apply checker. intro. split.
 - left. exact (PipelineLoadGuarded.quiet _ _ _ _ L N0 C).
 - exact (PipelineWalk.memory _ _ _ _ L E N W).
Qed.
Theorem with_lanes:(ready -> cases /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st /\ PipelineStoreReport.lanes env s j <-> ready).
Proof.
 intro D. split;[intros [C _];exact (necessary C)|].
 intro R. split;[exact (proj2 (checker D) R)|].
 exact (proj2 (proj2 (PipelineStoreWindow.all_modes _ _ _ _ L E F I K N0
    (proj1 (D R))) (proj1 R))).
Qed.
Theorem direct:PipelineDirect.direct old -> StqStaMode.direct old=true -> cases ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intros B D U.
 assert (Entry:PipelineDirect.entry old) by exact (conj F (conj I B)).
 assert (W:FrontTranslation.memory env s j).
 { destruct B as [Z|Z].
   - exact (PipelineWalk.bypass _ _ _ _ L E N Z).
   - exact (PipelineWalk.machine _ _ _ _ L E N Z (fun _=>D)). }
 rewrite (checker (fun _=>conj U W)). unfold ready.
 rewrite (KnownMismatch.seip_iff env s j i).
 split;intros [A R];split;try assumption.
 - exact (proj1 (PipelineStoreFault.port _ _ _ _ L E N Entry K D)
     (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) A)).
 - exact (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K)
     (proj2 (PipelineStoreFault.port _ _ _ _ L E N Entry K D) A)).
Qed.
Corollary bare_aligned:PipelineWalk.bare old -> cases ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof. intros B. exact (direct (or_introl B) (PipelineDirect.data_bare s j B)). Qed.
Corollary bare_no_kill:PipelineWalk.bare old ->
 (forall q u,0<=q<64 -> (8<=u /\ u+12<=j)%nat -> NpcDeepLdFlush.killed (fst(s u)) q=false) ->
 (PhysicalChecker.checked st <-> FaultData.aligned st /\ ~KnownMismatch.seip env s j i).
Proof.
 intros B U. apply (bare_aligned B). left. left.
 exact (PipelineStoreResidency.no_kill _ _ U).
Qed.
End Report.
End PipelineStoreChecker.
