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
From Huma Require Import HumaDutBus HumaDutLoadCore HumaDutReadZero
 HumaDutPipelineLoadEntry HumaDutPipelineLoadEntryPf HumaDutPipelineLoadWakeCapture
 HumaDutPipelineLoadTake HumaDutPipelineLoadPresent HumaDutPipelineLoadSample
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlush HumaDutNpcDeepLdState HumaDutNpcDeepLdGate
 HumaDutExLoadMux HumaDutExLoadAgIssue HumaDutMemReadySelector HumaDutMemReadyPayload
 HumaDutStqFastTypeQNoA HumaDutWbRobRetained HumaDutLdEnable HumaDutContNextGate HumaDutEdge.
From Huma Require Import HumaDutPipelineLoadWakeGo HumaDutPipelineLoadWakeSet.
Module PipelineLoadComplete.
Import PipelineLoadEntry NpcDeepLdKeep NpcDeepLdFlush.
Lemma transition init env s t q:DutTrace.legal init env s (S t) ->
 0<=q<64 -> buffered (fst(s(S t))) q ->
 let x:=value_in (fst(s t)) q in x=6 \/ x=9 \/ x=10.
Proof.
 intros L Q G. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (proj1 (andb_prop _ _ (PipelineLoadEntryPf.sent_group _ _ G))) as B.
 pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q B)) as D.
 change (state (fst(s(S t))) q=Bus.word (fst(s t)) (ReadZero.id (NpcDeepLdGate.incoming q))) in D.
 rewrite (forward _ _ H _ Q) in D. unfold buffered in G. now rewrite D in G.
Qed.
Theorem ready init env s j i:DutTrace.legal init env s j ->
 StqFastTypeQNoA.rv32im s j -> (i<8)%nat ->
 ContGate.rst (fst(s j))=true -> LdEnable.valid (fst(s j)) i=true ->
 MemReadyPayload.source s j i.
Proof.
 intros L N I R V. apply (proj2 (PipelineLoadEntryPf.reduce _ _ _ _ i L N I R V)).
 intros k b F q _ t [T [B [G _]]] W.
 pose proof (proj1 F) as J.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ K (proj1 (proj2 F)))) as Q.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as M.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ M)) as [d [H U]].
 destruct (MemReadySelector.available (fst(s t)) q) eqn:A;[reflexivity|].
 pose proof (PipelineLoadPresent.taking _ _ _ H Q A) as P.
 pose proof (proj1 (PipelineLoadTake.inactive _ _ _ H Q P)) as D.
 pose proof (PipelineLoadWakeGo.written _ _ _ H U Q (idle _ _ _ H Q B D) W
   (transition _ _ _ _ q M Q (G (S t) ltac:(lia)))) as X.
 pose proof (PipelineLoadWakeCapture.take _ _ _ H Q W (PipelineLoadWakeSet.res _ _ _ H U Q X)) as Y.
 rewrite Y in P. discriminate.
Qed.
End PipelineLoadComplete.
