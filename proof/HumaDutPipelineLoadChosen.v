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

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadReport.
From Huma Require Import HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPipelineLoadEffective HumaDutExLoadLast
 HumaDutExLoadReplay HumaDutExLoadRetire.
From Huma Require Import HumaDutExLoadAgIssue HumaDutWbRobRetained HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineLoadWord HumaDutPipelineLoadWordMux
 HumaDutPipelineLoadWordPins HumaDutPipelineLoadDevice HumaDutPipelineLoadRealign
 HumaDutPipelineLoadForward HumaDutPipelineLoadPaVa HumaDutPipelineLoadAgRoute
 HumaDutFrontTranslation HumaDutPipelineLoadChecker HumaDutChecker HumaDutReadZero HumaDutFrame.
From Huma Require Import HumaDutPipelineLoadPaths HumaDutPipelineLoadRawPins HumaDutPipelineLoadSelect.
Module PipelineLoadChosen.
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

Let va:=PipelineLoadEffective.address env s j.
Let op:=LoadHistory.key x.
Definition payload (z:Z):=bitSlice x 7 12<>0 ->
 ExLoadReplay.read s j i=PipelineLoadExtract.extract op z.
Definition ports k q:=
 let data:=fst(s k) in
 if PipelineLoadWordMux.device data q then payload (word data 268370 mod 2^32) else
 if PipelineLoadWordMux.cached data q then
  forall p,(14<=p<18)%nat -> PipelineLoadSelect.selected data q p ->
  payload (PipelineLoadExtract.lane (word data (ReadZero.id (PipelineLoadRawPins.port p))) va)
 else payload (PipelineLoadExtract.lane
  (word data (ReadZero.id (PipelineLoadWordPins.rest (PipelineLoadWordPins.row q)))) va).
Lemma exact_port k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (PipelineLoadPaths.response env s j k q <-> ports k q).
Proof.
 intros T q. pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 T)))) as Q. fold q in Q.
 unfold PipelineLoadPaths.response,PipelineLoadPaths.source,ports. fold i x op va.
 destruct (PipelineLoadWordMux.device (fst(s k)) q);[reflexivity|].
 destruct (PipelineLoadWordMux.cached (fst(s k)) q) eqn:C;[|reflexivity].
 destruct (PipelineLoadSelect.match_slot _ _ _ H Q (proj1 (andb_prop _ _ C))) as (p&R&A&U).
 rewrite U. split.
 - intros X l B D. rewrite (PipelineLoadSelect.unique _ _ l p ltac:(lia) D A). exact X.
 - intros X. exact (X p R A).
Qed.
Definition responses:=forall k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in PipelineLoadPaVa.current (fst(s k)) q=va -> ports k q.
Lemma data:PipelineLoadReport.safe env s j -> PipelineLoadAgRoute.prerequisites env s j ->
 (PipelineLoadWrite.value env s j <-> responses).
Proof.
 intros S0 D. rewrite (PipelineLoadPaths.data _ _ _ _ L E N F I K S0 D).
 split;intros Y k b T q V;[apply (proj1 (exact_port k b T))|apply (proj2 (exact_port k b T))];exact (Y k b T V).
Qed.
Theorem checker:(PipelineLoadChecker.ready env s j ->
 PipelineLoadAgRoute.prerequisites env s j /\ responses /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros X. apply (PipelineLoadPaths.checker _ _ _ _ L E N F I K).
 intros W. destruct (X W) as [A [B C]]. split;[exact A|]. split;[|exact C].
 intros k b T q V. exact (proj2 (exact_port k b T) (B k b T V)).
Qed.
End Report.
End PipelineLoadChosen.
