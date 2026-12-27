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
Module PipelineLoadPaths.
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
Definition source k q:=
 let data:=fst(s k) in let r:=PipelineLoadWordPins.row q in
 if PipelineLoadWordMux.device data q then word data 268370 mod 2^32 else
 let z:=if PipelineLoadWordMux.cached data q then PipelineLoadWordPins.y r else PipelineLoadWordPins.rest r in
 PipelineLoadExtract.lane (word data (ReadZero.id z)) va.
Definition response k q:=bitSlice x 7 12<>0 ->
 ExLoadReplay.read s j i=PipelineLoadExtract.extract op (source k q).
Lemma decode k b:PipelineLoadReport.safe env s j ->
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 PipelineLoadPaVa.current (fst(s k)) q=va ->
 (PipelineLoadWrite.value env s j <-> response k q).
Proof.
 intros S0 T q V.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 T)))) as Q. fold q in Q.
 rewrite (PipelineLoadWord.replay _ _ _ _ L E N F I K S0 k b T).
 unfold PipelineLoadWord.writes,PipelineLoadWord.decoded,response,source. fold i x op va q.
 destruct (PipelineLoadWordMux.device (fst(s k)) q) eqn:M.
 - rewrite (PipelineLoadDevice.device _ _ _ H Q M).
   assert (D:PipelineLoadRealign.position (word (fst(s k)) 268370) (word (fst(s k)) (LdOwnerRead.ff q 21))=
     PipelineLoadRealign.position (word (fst(s k)) 268370) va).
   { unfold PipelineLoadRealign.position,PipelineLoadRealign.off. rewrite <-V. unfold PipelineLoadPaVa.current.
     rewrite <- Znumtheory.Zmod_div_mod by (try lia;exists 1073741824;reflexivity). reflexivity. }
   rewrite D. unfold op,va,x,i. rewrite (PipelineLoadForward.aligned _ _ _ _ L E N F I K S0). reflexivity.
 - rewrite (PipelineLoadWordMux.select _ _ _ H Q),M. destruct (PipelineLoadWordMux.cached _ _);reflexivity.
Qed.
Definition responses:=forall k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in PipelineLoadPaVa.current (fst(s k)) q=va -> response k q.
Lemma data:PipelineLoadReport.safe env s j -> PipelineLoadAgRoute.prerequisites env s j ->
 (PipelineLoadWrite.value env s j <-> responses).
Proof.
 intros S0 D. split.
 - intros Y k b T q V. exact (proj1 (decode k b S0 T V) Y).
 - intros Y. destruct (PipelineLoadAgRoute.route _ _ _ _ L E N F I K S0 D) as (k&b&n&a&T&A&_&_&V&_).
   pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct T;lia)) as P.
   pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 T)))) as Q.
   pose proof (eq_trans (PipelineLoadPaVa.retained _ _ _ _ _ _ _ P Q A) V) as R.
   exact (proj2 (decode k b S0 T R) (Y k b T R)).
Qed.
Theorem checker:(PipelineLoadChecker.ready env s j ->
 PipelineLoadAgRoute.prerequisites env s j /\ responses /\ FrontTranslation.memory env s j) ->
 (PhysicalChecker.checked st <-> PipelineLoadChecker.ready env s j).
Proof.
 intros X. apply (PipelineLoadChecker.checker _ _ _ _ L E N F I K).
 intros W. destruct (X W) as [A [B C]]. destruct W as [S0 _].
 exact (conj (PipelineLoadAgRoute.origin _ _ _ _ L E N F I K S0 A) (conj (proj2 (data S0 A) B) C)).
Qed.
End Report.
End PipelineLoadPaths.
