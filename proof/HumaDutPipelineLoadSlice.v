From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutEdge HumaDutExLoadMux HumaDutReadZero
 HumaDutExLoadQueue HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdIqLsuPick
 HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuPriority
 HumaDutNpcDeepLdIqLsuPort HumaDutPipelineLoadDirect HumaDutPipelineLoadEqual HumaDutPipelineWriteIndex
 HumaDutPipelineLoadExtract HumaDutLoadHistory.
Import ListNotations Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Module PipelineLoadSlice.
Import ReadZero ExLoadQueue NpcDeepLdIqLsuPriority PipelineLoadDirect.
Lemma index r:In r lanes -> exists i,(14<=i<18)%nat /\ r=lane i /\
 id (first r)=NpcDeepLdIqLsuPort.bank_id i.
Proof.
 intros [<-|[<-|[<-|[<-|[]]]]];[exists 17%nat|exists 16%nat|exists 15%nat|exists 14%nat]; (split;[lia|split;reflexivity]).
Qed.
Lemma selected d st q z:observed d st -> NpcDeepLdIqLsuClean.lane st q z ->
 NpcDeepLdKeep.state st q=9 ->
 exists i,(14<=i<18)%nat /\ In (lane i) (inputs st q) /\
 word st (NpcDeepLdIqLsuPort.bank_id i)=q /\
 NpcDeepLdIqLsuMux.result st q=PipelineLoadEqual.payload st (lane i).
Proof.
 intros H V B. destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H V B) as (r&I&T&F&_).
 assert (R:In r (inputs st q)) by (apply filter_In;split;[exact I|unfold matches;rewrite T,F,Z.eqb_refl;reflexivity]).
 destruct (inputs st q) as [|a xs] eqn:E;[contradiction|].
 assert (Y:In a (inputs st q)) by (rewrite E;now left).
 apply filter_In in Y as [M W]. unfold matches in W. apply andb_true_iff in W as [_ W]. apply Z.eqb_eq in W.
 destruct (index a M) as (i&J&A&C). exists i. rewrite <-A,<-C. split;[exact J|]. split;[now left|].
 split;[exact W|]. exact (PipelineLoadEqual.head st q NpcDeepLdIqLsuDirect.portset a xs E).
Qed.
Theorem prior init env s p q z:
 DutTrace.legal init env s (S p) -> let d:=fst(s(S p)) in
 NpcDeepLdIqLsuClean.lane d q z -> NpcDeepLdKeep.state d q=9 ->
 let st:=fst(s p) in exists i,(14<=i<18)%nat /\ In (lane i) (inputs d q) /\
 address st i=q /\ (forall op,LoadHistory.loads op=true -> field st i=LoadHistory.funct3 op ->
 NpcDeepLdIqLsuMux.result d q=PipelineLoadExtract.extract op (shifted st i)).
Proof.
 intros L d V B st. destruct (ExLoadMux.frame _ _ _ _ L) as [g [H _]].
 destruct (selected _ _ _ _ H V B) as (i&I&A&W&R). exists i.
 rewrite (PipelineWriteIndex.next _ _ _ _ i L I) in W.
 split;[exact I|]. split;[exact A|]. split;[exact W|].
 intros op K F. apply (eq_trans R). exact (PipelineLoadDirect.value _ _ _ _ i op L I K F).
Qed.
End PipelineLoadSlice.
