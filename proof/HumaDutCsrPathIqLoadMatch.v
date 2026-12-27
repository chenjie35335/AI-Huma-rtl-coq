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
From Huma Require Import HumaDutCsrPathIqLoadRead HumaDutCsrPathIqLoadTag HumaDutCsrPathIqLoadSelect HumaDutCsrPathIqLoadPropagate
 HumaDutNpcDeepLdIqAgAge HumaDutNpcDeepLdIqAgDest HumaDutCsrPathIqIssuer HumaDutStqFastTypeQBHeldAccount.
Module CsrPathIqLoadMatch.
Import WbRobRetained StateNextProducer.
Lemma tag init env s k j n a z:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 mem_result (fst(s j)) n a z -> recorded_tag (fst(s j)) n=a.
Proof.
 intros L N J M. pose proof (prefix _ _ _ _ j L ltac:(lia)) as Lj.
 pose proof M as (c&e&p&_&Y&_). unfold ExLoadReplay.hit in Y.
 assert (R:flag (fst(s j)) PhysicalGuard.running=true)
    by (destruct (flag _ _) eqn:R;[reflexivity|discriminate]).
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lj R) as P.
 assert (Pos:(0<j)%nat).
 { destruct j;[|lia]. rewrite (GprPermit.reset0 _ _ _ _ L) in P;discriminate. }
 destruct (CsrPathIqLoadRead.trace _ _ _ _ _ _ _ Lj M) as [(q&Q&B&E&D)|A].
 2:{ exfalso. exact (NpcDeepLdIqNoSc.excluded _ _ _ _ _ Lj ltac:(intros x i X;apply N;lia)
   Pos (StateNextRetiredTag.run _ _ _ _ Lj P) A). }
 destruct (NpcDeepLdIqAgAge.origin _ _ _ j _ _ (prefix _ _ _ _ (S j) L ltac:(lia))
   ltac:(intros x i X;apply N;lia) Pos Q B E) as (b&t&W&V&T&U).
 rewrite <-U,<-D,(CsrPathIqLoadPropagate.propagated _ _ _ _ _ _ _ Lj Q W).
 destruct W as [_ [G [C [A _]]]].
 rewrite Z.mod_small by (apply (bitSlice_bounds 11 18)).
 rewrite (CsrPathIqLoadSelect.on_trace _ _ _ t _ (prefix _ _ _ _ t L ltac:(lia)) Q A).
 symmetry. exact (NpcDeepLdIqAgDest.same _ _ _ t n q (prefix _ _ _ _ (S t) L ltac:(lia))
   ltac:(intros x i X;apply N;lia) ltac:(lia) Q A T V).
Qed.
Lemma memory init env s k j a:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 a<>0 -> StqFastTypeQBHeldAccount.memory (fst(s j)) a.
Proof.
 intros L N J. exact (CsrPathIqIssuer.memory_at _ _ _ _ j a L N J
   (fun n z => tag _ _ _ _ _ n a z L N J)).
Qed.
Lemma issue init env s k j:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (j<k)%nat ->
 StateNextLocal.issuer (fst(s j)).
Proof.
 intros L N J. exact (CsrPathIqIssuer.issue _ _ _ _ j L N J (fun a _ n z => tag _ _ _ _ _ n a z L N J)).
Qed.
End CsrPathIqLoadMatch.
