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

From Huma Require Import HumaDutNpcDeepLdIqLsuSticky HumaDutRobFlags.
Module NpcDeepLdIqLsuOnce.
Import NpcDeepLdIqLsuSticky ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdWires NpcDeepLdDefer.
Local Opaque wires ExLoadArray.item ExLoadArray.base.
Lemma once d st q:observed d st -> 0<=q<64 -> second st q=true -> NpcDeepLdFree.deferred st q=false.
Proof.
 intros H Q S0.
 pose proof (proj1 (forallb_forall _ _) rows (Z.to_nat q) ltac:(apply in_seq;lia)) as J.
 unfold testrow in J. rewrite Z2Nat.id in J by lia. cbv zeta in J.
 rewrite !andb_true_iff,Z.eqb_eq in J.
 destruct J as [[[[[A B] C] D] E] [[[[F G] I] K] M]].
 pose proof (verified _ Q) as V. unfold NpcDeepLdWires.check in V.
 pose proof (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ V)))))))))))) as C4.
 pose proof (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C49.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C51.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))))) as C53.
 pose proof (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C55.
 pose proof (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V)))))))))))) as C57.

 destruct (andb_prop _ _ A) as [_ W].
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ W)) as R.
 change (PhysicalGuard.read d st (id (NpcDeepLdDefer.lookup q 17)) (second st q)) in R.
 rewrite S0 in R.
 unfold wiretest in C49.
 pose proof (logical d st H _ _ _ _ _ (drive_ok _ _ _ _ C49)
   (RobFlags.bit_at _ _ H (t (wires q 18) 64 q) ltac:(split;[exact (width_ok _ _ _ C4)|cbn [t Bus.offset Bus.size];lia]))
   (NpcDeepLdDefer.neg _ _ H q _ _ _ _ F R)) as U.
 rewrite andb_false_r in U.

 destruct (andb_prop _ _ B) as [_ B0].
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ B0)) as Spec. rewrite <-G in Spec.
 pose proof (joinbit _ _ H _ _ _ _ _ _ C51 U Spec) as V0.
 apply (off_value d st (wires q 13%nat)).
 apply (andl _ _ H _ _ _ _ C57);[exact (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V))))))))))))|].
 apply (andl _ _ H _ _ _ _ C55);[exact (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ V))))))))))))|].
 apply (andl _ _ H _ _ _ _ C53);[exact (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ V))))))))))))))|].
 exact V0.
Qed.
End NpcDeepLdIqLsuOnce.
