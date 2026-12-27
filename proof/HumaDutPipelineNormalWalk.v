From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutSlots HumaDutPriority HumaDutPipelineIntegerReport
 HumaDutStqFastTypeQNoA HumaDutOrdinaryEntry HumaDutGprOrigin HumaDutGprOriginMatch HumaDutCsrEvent
 HumaDutChecker.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.

From Huma Require Import HumaDutPipelineWalk HumaDutPipelineNormal HumaDutStqStaMode
 HumaDutStqFastTypeStore HumaDutRobDoneSpan HumaDutCsrPathCommand.
From Huma Require Import HumaDutLoadCore HumaDutBus.
Import Bus LoadLogic.
Module PipelineNormalWalk.
Section Step.

Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis D:PipelineNormal.request env s j i x.

Lemma store_only : PipelineWalk.access x -> x mod 128=35.
Proof.
 intros [A|A];auto. destruct D as [I|[[[B _] _]|[S0 _]]].
 - destruct (PipelineIntegerReport.encoding _ _ _ _ I) as [X|[X|[[X _]|[X _]]]];congruence.
 - destruct B as [B|[B|B]];congruence.
 - exact (StqFastTypeStore.store_opcode _ S0).
Qed.
Definition needed := RobSpan.count old=S i -> flag (env j) 6=true ->
 flag (env j) 5=CsrPathCommand.previous env s j.
Theorem checker : PipelineWalk.request env s j i x ->
 (PhysicalChecker.checked st <-> needed).
Proof.
 intro Q. exact (PipelineNormal.checker _ _ _ _ L E N C D (PipelineWalk.memory _ _ _ _ L E N Q)).
Qed.
Theorem bare : PipelineWalk.bare old -> (PhysicalChecker.checked st <-> needed).
Proof.
 intro B. exact (PipelineNormal.checker _ _ _ _ L E N C D (PipelineWalk.bypass _ _ _ _ L E N B)).
Qed.
Theorem machine : word old 235493=3 -> (x mod 128=35 -> StqStaMode.direct old=true) ->
 (PhysicalChecker.checked st <-> needed).
Proof.
 intros M Q. exact (PipelineNormal.checker _ _ _ _ L E N C D
   (PipelineWalk.machine _ _ _ _ L E N M (fun A=>Q (store_only A)))).
Qed.
Theorem port n : (n<=70)%nat ->
 ((2<=n<=11)%nat -> PipelineWalk.request env s j i x) ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> needed)).
Proof.
 intros B W. split.
 - intros P R. apply (proj1 (PipelineNormal.passes_iff _ _ _ _ L E N C D n ltac:(lia)) P R).
 - exact (PipelineNormal.port _ _ _ _ L E N C D n B (fun R=>PipelineWalk.memory _ _ _ _ L E N (W R))).
Qed.
End Step.
End PipelineNormalWalk.
