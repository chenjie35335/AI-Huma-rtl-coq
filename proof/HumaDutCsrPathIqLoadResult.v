From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained HumaDutStqFastTypeQPlain HumaDutStateNextProducer
 HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqLoadPending HumaDutNpcDeepLdIqNoSc HumaDutNpcDeepLdIqMemory
 HumaDutStqFastTypeQBHeldSeedMem HumaDutStqFastTypeQBHeldBefore HumaDutGuard HumaDutExLoadReplay
 HumaDutGprPermit HumaDutStateNextRetiredTag.
Module CsrPathIqLoadResult.
Import WbRobRetained StateNextProducer.
Lemma selected init env s k j n a z:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 mem_result (fst(s j)) n a z -> (0<j)%nat /\ NpcDeepLdIqMemory.read_ld (fst(s j)) n.
Proof.
 intros L N J M. pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 pose proof M as (c&e&p&_&Y&_). unfold ExLoadReplay.hit in Y.
 assert (R:flag (fst(s j)) PhysicalGuard.running=true)
    by (destruct (flag _ _) eqn:R;[reflexivity|discriminate]).
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lj R) as P.
 assert (Pos:(0<j)%nat).
 { destruct j;[|lia]. rewrite (GprPermit.reset0 _ _ _ _ L) in P;discriminate. }
 split;[exact Pos|].
 destruct (StqFastTypeQBHeldSeedMem.trace _ _ _ _ _ _ _ Lj M) as [A|A];[exact A|].
 exfalso. exact (NpcDeepLdIqNoSc.excluded _ _ _ _ _ Lj ltac:(intros x i X;apply N;lia)
   Pos (StateNextRetiredTag.run _ _ _ _ Lj P) A).
Qed.
Lemma active init env s k j n a z:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 mem_result (fst(s j)) n a z -> StateNextLocal.active (fst(s j)) n.
Proof.
 intros L N J M. destruct (selected _ _ _ _ _ _ _ _ L N J M) as [Pos A].
 exact (CsrPathIqLoadPending.selected _ _ _ _ _ (prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros u i T;apply N;lia) Pos A).
Qed.
End CsrPathIqLoadResult.
