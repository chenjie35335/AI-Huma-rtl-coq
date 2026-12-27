From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutLdOwnerPins HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdIqRpPipePins HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuMux.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutLoadCore.
Import Frame Select LoadLogic.
Module NpcDeepLdIqRpPipe.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdIqLsuPairs NpcDeepLdIqRpPipePins.
Definition vacant st q:=forall i,(14<=i<18)%nat -> valid st i=true -> address st i<>q.
Lemma miss d st q i n x:
 observed d st -> 0<=q<64 -> (14<=i<18)%nat -> vacant st q ->
 stage (ResultCheck.cache mask) q i n x=true ->
 good d st 1 x 0 -> good d st 1 (op (route q n)) 0.
Proof.
 intros H Q I A P B. unfold stage in P. cbv zeta in P. rewrite !andb_true_iff in P.
 destruct P as [[[[W1 W2] W3] W4] W5].
 unfold wiretest in W4.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ W4) (tap_bit _ _ H _ _ _ (width_ok _ _ _ W1))
   (NpcDeepLdIqLsuMux.test _ _ _ _ q H Q (width_ok _ _ _ W2) (drive_ok _ _ _ _ W5))) as T.
 assert (U:valid st i && (address st i=?q)=false).
 { rewrite andb_false_iff. destruct (valid st i) eqn:G;auto. right;apply Z.eqb_neq;exact (A _ I G). }
 unfold valid,address in U. rewrite U in T.
 exact (mux d st H _ _ _ 1 _ _ _ _ 1 0 (drive_ok _ _ _ _ W3) ltac:(lia)
    T ltac:(split;[lia|reflexivity]) B).
Qed.
Lemma absent d st q:observed d st -> 0<=q<64 -> vacant st q ->
 flag st (id (NpcDeepLdWires.wires q 35%nat))=false.
Proof.
 intros H Q A.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 D].
 destruct (andb_prop _ _ X1) as [X2 C]. destruct (andb_prop _ _ X2) as [X3 B].
 destruct (andb_prop _ _ X3) as [E U]. apply Z.eqb_eq in E.
 pose proof (miss d st q 14%nat _ _ H Q ltac:(lia) A D ltac:(split;[lia|reflexivity])) as F.
 pose proof (miss d st q 15%nat _ _ H Q ltac:(lia) A C F) as G.
 pose proof (miss d st q 16%nat _ _ H Q ltac:(lia) A B G) as J.
 pose proof (miss d st q 17%nat _ _ H Q ltac:(lia) A U J) as K.
 rewrite <- E. exact (off_value d st _ (proj2 K)).
Qed.
End NpcDeepLdIqRpPipe.
