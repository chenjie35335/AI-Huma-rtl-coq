From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate.
From Huma Require Import HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLdIqRpKill.

From Huma Require Import HumaDutExLoadBits.

From Huma Require Import HumaDutEdge HumaDutTrace HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuStage.
Module PipelineEpochStage.
Import ReadZero NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs.
Lemma survives d st q:observed d st -> 0<=q<64 -> flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=false ->
 Z.testbit (word st 94450) q=true.
Proof.
 intros H Q V.
 pose proof (ArbBus.evaluate d st _ H NpcDeepLdIqRpKill.valid) as X. rewrite NpcDeepLdIqRpKill.size in X.
 assert (D:drives (L 94450 295 211) 64 (ExLoadBits.invert (RV.resize 64 (ArbBus.expr NpcDeepLdIqRpKill.kills))))
  by (vm_compute;reflexivity).
 pose proof (ExLoadBits.drive _ _ H _ 64 _ _ ltac:(lia) D
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized _ _ 64 _ _ ltac:(lia) (ExLoadBits.from_good _ _ _ _ _ X))) q Q) as E.
 pose proof (ArbBus.slice d st _ q 1 _ H NpcDeepLdIqRpKill.valid ltac:(lia) ltac:(lia)
   ltac:(rewrite NpcDeepLdIqRpKill.size;lia) (NpcDeepLdIqRpKill.field q Q)) as F.
 change (bitSlice (ArbBus.val st NpcDeepLdIqRpKill.kills) q (q+1)=word st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))) in F.
 unfold flag in V. rewrite <-F,Reclaim.extract in V by lia. refine (eq_trans E _). unfold ExLoadBits.test. now rewrite V.
Qed.

Lemma target init env s k q :
 DutTrace.legal init env s (S k) -> 0<=q<64 ->
 flag (fst(s k)) (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=false ->
 (exists i,(14<=i<18)%nat /\ pick (fst(s k)) 1 (v (line1 i))=1 /\ pick (fst(s k)) 6 (entry (line1 i))=q) ->
 exists i,(14<=i<18)%nat /\ valid (fst(s(S k))) i=true /\ address (fst(s(S k))) i=q.
Proof.
 intros L Q F (i&I&V&M).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exists i. split;[exact I|]. split.
 - rewrite (live _ _ _ _ _ L I). unfold index. rewrite V,M,(survives _ _ _ H Q F). reflexivity.
 - unfold address. rewrite (proj1 (registers _ _ _ _ _ L I)). exact M.
Qed.
End PipelineEpochStage.
