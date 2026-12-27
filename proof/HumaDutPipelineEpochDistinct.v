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

From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLdOwnerUpdate.
From Huma Require Import HumaDutNpcDeepLdState.

From Huma Require Import HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqLsuBack.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdArmed HumaDutNpcDeepLdKeep
 HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineWriteFlush HumaDutPipelineWriteCool HumaDutPipelineWriteGap
 HumaDutCsrPathIqLoadPending HumaDutExLoadAgUpdate HumaDutNpcDeepLdWindow.
Module PipelineEpochDistinct.
Theorem allocated init env s j q :
 DutTrace.legal init env s (S(S(S j))) -> StqFastTypeQPlain.no_atomic s (S(S(S j))) -> (0<j)%nat ->
 0<=q<64 -> MatchDecodeBus.powered (env j)=true -> MatchDecodeBus.powered (env (S j))=true ->
 LdOwnerUpdate.allocated (fst(s j)) q=true -> LdOwnerUpdate.allocated (fst(s(S(S j)))) q=false.
Proof.
 intros L N J Q P R A. destruct (LdOwnerUpdate.allocated (fst(s(S(S j)))) q) eqn:B;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as U. pose proof (DutEdge.previous _ _ _ _ U) as D.
 pose proof (PipelineWriteFlush.quiet _ _ _ _ _ U Q B) as X.
 pose proof (PipelineWriteCool.blocked_after _ _ _ _ _ U Q B) as Y.
 pose proof (proj1 (NpcDeepLdIqLsuBack.guards _ _ _ _ L N)) as G.
 pose proof (proj1 (G j ltac:(lia)) q Q A) as T.
 pose proof (proj1 (G (S(S j)) ltac:(lia)) q Q B) as V.
 assert (C:NpcDeepLdArmed.quiet s q j=true).
 { unfold NpcDeepLdArmed.quiet. destruct (ExLoadAgUpdate.accepted (fst(s j)) q) eqn:Z;[|reflexivity].
   pose proof (proj2 (CsrPathIqLoadPending.closes _ _ _ _ L N j ltac:(lia) q Q) Z). congruence. }
 assert (E:NpcDeepLdArmed.quiet s q (S j)=true).
 { unfold NpcDeepLdArmed.quiet. destruct (ExLoadAgUpdate.accepted (fst(s(S j))) q) eqn:Z;[|reflexivity].
   pose proof (PipelineWriteGap.above _ _ _ _ L N q j (S j) Q ltac:(lia) A Z). lia. }
 unfold NpcDeepLdState.busy in T,V. rewrite negb_false_iff,Z.eqb_eq in T,V.
 pose proof (NpcDeepLdArmed.idle _ _ _ _ _ D Q (conj (NpcDeepLifeWait.power _ _ _ _ (DutEdge.previous _ _ _ _ D) P) X) C
   ltac:(unfold NpcDeepLdKeep.state;lia)) as M.
 unfold NpcDeepLdWindow.pushed in M. rewrite A in M.
 pose proof (NpcDeepLdArmed.idle _ _ _ _ _ U Q (conj (NpcDeepLifeWait.power _ _ _ _ D R) Y) E ltac:(lia)) as H.
 rewrite M in H. destruct (NpcDeepLdWindow.pushed _ _ _) in H;unfold NpcDeepLdKeep.state in H;lia.
Qed.
End PipelineEpochDistinct.
