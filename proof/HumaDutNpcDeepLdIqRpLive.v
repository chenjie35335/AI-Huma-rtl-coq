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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutEdgeRetire.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutReadZero HumaDutPc.

From Huma Require Import HumaDutLdOwnerUpdate HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush HumaDutStq
 HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdCutPins.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIqRpHold
 HumaDutNpcDeepLdIqRpPipe HumaDutMatchDecodeBus HumaDutNpcBankCheck.
Module NpcDeepLdIqRpLive.
Import ReadZero NpcBankCheck NpcDeepLdState NpcDeepLdKeep.
Definition live st q:=0<=q<64 /\ state st q=2 /\ NpcDeepLdIqRpPipe.vacant st q.
Lemma update init env s k q:
 DutTrace.legal init env s (S k) -> 0<=q<64 -> MatchDecodeBus.powered (env k)=true ->
 state (fst(s(S k))) q=NpcDeepLdFlush.value_in (fst(s k)) q.
Proof.
 intros L B A.
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as W.
 unfold check in W. rewrite Z2Nat.id in W by lia. cbv zeta in W.
 rewrite !andb_true_iff,Z.eqb_eq in W. destruct W as [[[X P] T] M].
 apply latch_ok in P. apply width_ok in T. apply drive_ok in M.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G J]]. rewrite A in J.
 destruct (PhysicalPc.get _ _ G _ _ _ _ T) as [C D].
 pose proof (masked_value _ _ G _ 4 _ true _ M ltac:(lia) C J D) as Y.
 rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
 rewrite <-(NpcDeepLdFlush.forward _ _ G _ B).
 unfold state,word at 1. rewrite <-X,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)),Y. reflexivity.
Qed.
Import NpcDeepLdGate NpcDeepLdCutPins NpcDeepLdCut.
Lemma protected_row d st q:observed d st -> routed d st -> live st q ->
 LdOwnerUpdate.allocated st q=false -> flag st (id (dead (NpcDeepLdGate.route q)))=false ->
 NpcDeepLdFlush.value_in st q=2.
Proof.
 intros H R (Q&B&V0) A X.
 destruct (NpcDeepLdIqRpHold.early _ _ _ H R Q B V0) as [Y0 Y1].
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
 rewrite Z1 in L. rewrite <-O in L. rewrite Y0 in N.
 unfold NpcDeepLdFlush.value_in. rewrite N,L,A,Y1. destruct (NpcDeepLdFlush.replay st q);reflexivity.
Qed.
End NpcDeepLdIqRpLive.
