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
From Huma Require Import HumaDutPipelineLoadPayload HumaDutPipelineLoadWrite.
From Huma Require Import HumaDutPipelineLoadRaw HumaDutPipelineLoadExtract
 HumaDutPipelineLoadEffective HumaDutPipelineLoadPhysical HumaDutPipelineStorePhysical
 HumaDutPipelineLoadLane HumaDutExLoadResolve HumaDutExLoadLast HumaDutExLoadTree
 HumaDutExLoadReplay HumaDutExLoadRetire HumaDutReadZero HumaDutFrame.
Module PipelineLoadValue.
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
Definition result k b:=PipelineLoadExtract.extract op (PipelineLoadExtract.lane
 (word (fst(s k)) (ReadZero.id (ExLoadTree.raw b))) va).
Definition report:= exists k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 ExLoadResolve.pa (fst(s k)) b=PipelineStorePhysical.compose old i va /\
 ExLoadResolve.width (fst(s k)) b=LoadHistory.bits op /\
 (bitSlice x 7 12<>0 -> result k b=ExLoadReplay.read s j i).
Hypothesis Safe:PipelineLoadReport.safe env s j.
Lemma payload k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 PipelineLoadWrite.data st op=Some (result k b).
Proof.
 intro T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineLoadEffective.effective _ _ _ _ L E N F I K Safe) as [A B].
 unfold st,op,result,PipelineLoadExtract.lane,va.
 rewrite (PipelineLoadExtract.selection _ _ H _ K),(PipelineLoadLane.shift _ _ H),
  (PipelineLoadRaw.last _ _ _ _ _ _ L T),<-A,B. reflexivity.
Qed.
Theorem exact_report: PipelineLoadPayload.origin env s j /\ PipelineLoadWrite.value env s j <-> report.
Proof.
 unfold PipelineLoadPayload.origin,ExLoadResolve.at_write,PipelineLoadWrite.value.
 rewrite (PipelineLoadPhysical.address _ _ _ _ L E N F I K Safe).
 fold st old i x va op. split.
 - intros [(k&b&T&A&W) D]. exists k,b. refine (conj T (conj A (conj W _))).
   intro R. specialize (D R). rewrite (payload _ _ T) in D. now injection D.
 - intros (k&b&T&A&W&D). split;[exists k,b;auto|]. intro R. rewrite (payload _ _ T),D by exact R. reflexivity.
Qed.
End Report.
End PipelineLoadValue.
