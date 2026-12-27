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

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import Select ReadZero Bus LoadLogic LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck HumaDutGuard.

From Huma Require Import HumaDutNpcDeepLdIqLsuMark HumaDutPc.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdMask HumaDutExLoadQueue
 HumaDutExLoadAgSelect.

From Huma Require Import HumaDutNpcDeepLdIqLsuMuxPins HumaDutNpcDeepLdIqLsuBank.
Module NpcDeepLdIqLsuMux.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdIqLsuMark NpcDeepLdMask ExLoadQueue NpcDeepLdIqLsuDirect
 NpcDeepLdIqLsuMuxPins.
Local Opaque route.
Definition selected st q c:=flag st (id (live_in (data c))) && (word st (id (first (data c)))=?q).
Definition pick st q c v:=if selected st q c then word st (id (immediate (data c))) else v.
Definition result st q:=fold_right (pick st q) 0 portset.
Lemma test d st l a q:observed d st -> 0<=q<64 -> atwidth a 6 ->
 drives l 1 (if q=?0 then VExprUniOp VUniNot (op a) else VExprBinOp VBinEq (op a) (RV.lit 6 q)) ->
 PhysicalGuard.read d st (id l) (word st (id a)=?q).
Proof.
 intros H Q W D. destruct (q=?0) eqn:B.
 - apply Z.eqb_eq in B. subst q.
   destruct (PhysicalPc.get d st H _ _ _ _ W) as [N X].
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold rd in X. rewrite X.
   set (u:=word st (id a)) in *. change (0<=u<64) in N.
   assert (A:u=Z.of_nat (Z.to_nat u)) by lia. assert (K:(Z.to_nat u<64)%nat) by lia.
   rewrite A. remember (Z.to_nat u) as i. do 64 (destruct i;[reflexivity|]). lia.
 - exact (ExLoadAgSelect.equal _ _ H (pin l) 6 (op a) (RV.lit 6 q) (word st (id a)) q D
    (PhysicalPc.get d st H _ _ _ _ W) ltac:(split;[lia|reflexivity])).
Qed.
Lemma select d st q c i x v:
 observed d st -> 0<=q<64 -> stage (ResultCheck.cache mask) q c i x=true ->
 good d st 32 x v -> good d st 32 (op (route q i)) (pick st q c v).
Proof.
 intros H Q P B. unfold stage in P. cbv zeta in P. rewrite !andb_true_iff in P.
 destruct P as [[[[[W0 W1] W2] W3] W4] W5].
 unfold wiretest in W4.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ W4) (tap_bit _ _ H _ _ _ (width_ok _ _ _ W1))
   (test _ _ _ _ q H Q (width_ok _ _ _ W2) (drive_ok _ _ _ _ W5))) as T.
 exact (mux d st H _ _ _ 32 _ _ _ _ _ _ (drive_ok _ _ _ _ W3) ltac:(lia)
    T (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ W0)) B).
Qed.
Lemma delivered d st q:observed d st -> 0<=q<64 ->
 NpcDeepLdIqLsuBank.val st q 14%nat=result st q.
Proof.
 intros H Q.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X. destruct (andb_prop _ _ X) as [X0 D].
 destruct (andb_prop _ _ X0) as [X1 C]. destruct (andb_prop _ _ X1) as [X2 B].
 destruct (andb_prop _ _ X2) as [X3 A]. apply Z.eqb_eq in X3.
 pose proof (select _ _ _ _ _ _ 0 H Q D ltac:(split;[lia|reflexivity])) as F.
 pose proof (select _ _ _ _ _ _ _ H Q C F) as G.
 pose proof (select _ _ _ _ _ _ _ H Q B G) as J.
 pose proof (select _ _ _ _ _ _ _ H Q A J) as W.
 pose proof (proj2 (andb_prop _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ A)))))) as E.
 unfold NpcDeepLdIqLsuBank.val. rewrite <- X3.
 exact (ExLoadMux.write d st H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ E)) (proj2 W)).
Qed.
End NpcDeepLdIqLsuMux.
