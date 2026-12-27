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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutLdOwnerUpdate HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutExLoadBits.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqRpKill.

From Huma Require Import HumaDutNpcDeepLdResponse HumaDutExLoadBits.
Module NpcDeepLdIqRpIssued.
Import ReadZero NpcDeepLdKeep.
Lemma survives d st q:observed d st -> 0<=q<64 -> Z.testbit (word st 94450) q=true ->
 flag st (id (NpcDeepLdGate.dead (NpcDeepLdGate.route q)))=false.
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
 unfold flag. rewrite <-F,Reclaim.extract by lia. apply negb_true_iff. exact (eq_trans (eq_sym E) V).
Qed.
Import NpcDeepLdGate NpcDeepLdCutPins NpcDeepLdCut.
Lemma protected_row d st q:observed d st -> routed d st -> 0<=q<64 -> state st q=1 -> ExLoadAgUpdate.accepted st q=true ->
 LdOwnerUpdate.allocated st q=false -> flag st (id (dead (NpcDeepLdGate.route q)))=false ->
 NpcDeepLdFlush.value_in st q=2.
Proof.
 intros H R Q B V0 A X.
 assert (W0:writing st q=false).
 { destruct (writing st q) eqn:W;[|reflexivity].
   pose proof (NpcDeepLdResponse.response d st H q Q W) as T. unfold NpcDeepLdResponse.returning in T. rewrite B in T. discriminate. }
 destruct (NpcDeepLdKeep.early d st q H R Q ltac:(lia) W0) as [Y0 Y1]. rewrite V0 in Y1.
 destruct (valid q Q) as (U&V&W&Y&J&D&E&G&K&M&C&_&_&_&R1&_).
 destruct (NpcDeepLdGate.valid _ Q) as (_&T&_&Hc&_&B0&_&_&_&_&_&_&N0&D0&_&_&_&_&_&P).
 pose proof (blocked _ _ H _ _ _ _ _ _ R1 (width_of _ _ _ U) V W Y J) as Z0.
 pose proof (blocked _ _ H _ _ _ _ _ _ (width_of _ _ _ C) (width_of _ _ _ D) E G K M) as Z1.
 unfold state in B.
 rewrite (disj4 _ _ H _ _ Hc U),T,B in Z0.
 rewrite (disj4 _ _ H _ _ (width_of _ _ _ P) D),(choose_value _ _ H q _ _ Q R1 C),A,(advanced _ _ H q Q A),Y1 in Z1.
 destruct (NpcDeepLdFlush.alive_reset _ _ H _ Q) as (O&L&N).
 pose proof (Stq.neg _ _ H (Stq.Pin (id (ok (NpcDeepLdGate.route q))) (ReadZero.page (ok (NpcDeepLdGate.route q))) (idx (ok (NpcDeepLdGate.route q)))) _ _ N0 (tap_bit _ _ H _ _ _ (width_of _ _ _ D0))) as K0.
 pose proof (ReadRoute.bit_value _ _ _ _ K0) as K1. cbn [Stq.id] in K1.
 rewrite K1,X,Z0 in O. apply (f_equal negb) in O. rewrite !negb_involutive in O.
 rewrite Z1 in L. replace (1=?0) with (2=?0) in O by reflexivity. rewrite <-O in L. rewrite Y0 in N.
 unfold NpcDeepLdFlush.value_in. rewrite N,L,A,Y1. destruct (NpcDeepLdFlush.replay st q);reflexivity.
Qed.
End NpcDeepLdIqRpIssued.
