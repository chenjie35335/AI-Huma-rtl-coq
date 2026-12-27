From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutBus HumaDutTrace HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqRingRank HumaDutGprPermitFlow HumaDutStateNextInput
 HumaDutStateNextSource HumaDutWbRobRetained.

From Huma Require Import HumaDutNpcDeepLdIqBusyGrant HumaDutNpcDeepLdIqBusySend
 HumaDutNpcDeepLdIqBusyBits HumaDutNpcDeepLdIqBusySet HumaDutWbRobOwner HumaDutWbRobEnqueue
 HumaDutWbRobEdge HumaDutCsrPathIqMoveIdle HumaDutStqFastTypeQBWakeStart.
Module NpcDeepLdIqBusySeed.
Import WbRobRetained StqFastTypeQBWakeStart NpcDeepLdIqBusyBits.
Lemma set_busy init env s q n v :
 DutTrace.legal init env s (S q) -> owner s (S q) v n -> 0<v<128 ->
 WbRobEdge.replaced (fst(s q)) n=true -> offered (fst(s q)) v=true.
Proof.
 intros L [[A Tag] _] V Repl.
 pose proof (proj1 (proj1 A)) as N.
 destruct (CsrPathIqMoveIdle.original _ _ _ _ _ L ltac:(lia) A) as
  (t&m&p&h&[[T [R X]] D]&P&E&B&Depth&Took&_).
 assert (Z:q=S t).
 { destruct (Nat.eq_dec q (S t));[assumption|]. specialize (X q ltac:(lia)). congruence. }
 subst q.
 pose proof (proj1 (proj1 D)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as L1.
 pose proof (DutEdge.previous _ _ _ _ L1) as L0.
 destruct (Frame.at_edge _ _ _ _ L1) as [d H].
 destruct (WbRobEnqueue.selected _ _ _ _ H N D) as [RR C].
 pose proof (WbRobOwner.at_alloc _ _ _ _ _ L N RR) as G. cbv zeta in G.
 rewrite Tag,C in G. destruct (flag _ _) eqn:J;[|lia].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L0 ltac:(pose proof (proj1 P);lia))) as [e W].
 pose proof (NpcDeepLdIqBusyGrant.ask _ _ m W I (proj1 (CsrPathIqRingRank.rank _ _ W _ _ I B Took))) as K.
 pose proof (NpcDeepLdIqBusyGrant.forwarded _ _ _ _ _ _ L0 I P) as [Y F].
 pose proof (StateNextSource.hold _ _ _ _ _ L1 I) as Hold.
 apply (NpcDeepLdIqBusySet.target _ _ _ m H V I).
 - apply (NpcDeepLdIqBusySend.send _ _ _ H (proj1 D)).
   + now rewrite (GprPermitFlow.latchR _ _ _ _ _ L1 I),Y.
   + rewrite Hold,F,E. reflexivity.
 - assert (Eq:word (fst(s(S t))) (235505+35*Z.of_nat m)=fst (StateNextInput.old (fst(s(S t))) m))
   by (do 8 (destruct m;[reflexivity|]);lia).
   rewrite Eq,Hold. exact (eq_sym G).
Qed.
End NpcDeepLdIqBusySeed.
