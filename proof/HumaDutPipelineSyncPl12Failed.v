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
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutBus HumaDutLdOwnerPins HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus LoadLogic LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdDefer HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval
 HumaDutNpcDeepLdFree HumaDutNpcBankCheck HumaDutGuard.

From Huma Require Import HumaDutNpcDeepLdIqLsuFault HumaDutRobFlags.
Module PipelineSyncPl12Failed.
Import NpcDeepLdIqLsuFault ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdWires NpcDeepLdDefer.
Local Opaque wires ExLoadArray.item ExLoadArray.base.
Lemma clear d st q:observed d st -> 0<=q<64 -> failed st q=true -> NpcDeepLdFree.deferred st q=false.
Proof.
 intros H Q S0.
 pose proof (proj1 (forallb_forall _ _) rows (Z.to_nat q) ltac:(apply in_seq;lia)) as J.
 unfold testrow in J. rewrite Z2Nat.id in J by lia. cbv zeta in J.
 rewrite !andb_true_iff,Z.eqb_eq in J.
 destruct J as [[[[[A B] C] D] E] [[[[F G] I] K] M]].
 pose proof (verified _ Q) as V. unfold NpcDeepLdWires.check in V.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))))) as C53.
 pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C55.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C57.


 destruct (andb_prop _ _ C) as [_ W].
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ W)) as R.
 change (PhysicalGuard.read d st (id (NpcDeepLdDefer.lookup q 10)) (failed st q)) in R.
 rewrite S0 in R.
 apply (off_value d st (wires q 13%nat)).
 apply (andl _ _ H _ _ _ _ C57);[exact (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V))))))))))))|].
 apply (andl _ _ H _ _ _ _ C55);[exact (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V))))))))))))|].
  pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C51.
 unfold wiretest in C51. apply drive_ok in C51.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ C51)) as T.
 pose proof (joinbit _ _ H _ _ _ _ _ _ C53 T (NpcDeepLdDefer.neg _ _ H q _ _ _ _ I R)) as Z1.
 rewrite andb_false_r in Z1. exact Z1.
Qed.
End PipelineSyncPl12Failed.
