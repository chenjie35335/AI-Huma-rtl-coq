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
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutTrace HumaDutEdge HumaDutTrapLogic.
Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutCsrPathFreeReq HumaDutCsrPathFreeOffer HumaDutCsrPathIqRingRank
 HumaDutGprPermitFlow HumaDutStateNextInput HumaDutStateNextSource HumaDutStqWrite.
Module NpcDeepLdIqBusyGrant.
Lemma ask d st i : observed d st -> (i<8)%nat -> CsrPathIqRingRank.ask st i=true ->
 GprPermitFlow.db st i=1.
Proof.
 intros H I. destruct (CsrPathFreeReq.network _ I) as (T&E&U&J&V&K).
 pose proof (CsrPathFreeOffer.index _ _ _ H I) as IX.
 pose proof (tap_bit d st H _ _ _ T) as M0.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ U)) as M1.
 pose proof (tap_bit d st H _ _ _ (width_of _ _ _ V)) as M2.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ E IX M0) as R4.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ J R4 M1) as R5.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ K R5 M2) as R6.
 unfold CsrPathIqRingRank.ask. pose proof (ReadRoute.bit_value _ _ _ _ R6) as Z.
 cbn [ReadZero.id] in Z. rewrite Z,!andb_true_iff. intros [[[_ X] _] _].
 change (StqWrite.cut (word st (GprPermitFlow.dec i)) 0 1=1).
 apply Z.eqb_eq in X. rewrite X. reflexivity.
Qed.
Lemma forwarded init env s t i p :
 DutTrace.legal init env s t -> (i<8)%nat ->
 StateNextSource.selected env s i t p ->
 GprPermitFlow.wb (fst(s t)) i=GprPermitFlow.db (fst(s p)) i /\
 snd (StateNextInput.packet (fst(s t)) i)=Z.b2z (StateNextInput.elim (fst(s p)) i).
Proof.
 intros L I A. induction t as [|t IH];destruct A as (B&R&T&D&F);[lia|].
 rewrite (GprPermitFlow.dispatch _ _ _ _ _ L I),(StateNextSource.update _ _ _ _ _ L I).
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,T. unfold StateNextInput.result. rewrite D. destruct (StateNextInput.elim _ _);auto.
 - destruct (F (S t) ltac:(lia)) as [X Y].
   rewrite X,Y,(StateNextSource.hold _ _ _ _ _ L I),(GprPermitFlow.latchR _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L)). split;[lia|]. refine (conj R (conj T (conj D _))). intros k K. apply F. lia.
Qed.
End NpcDeepLdIqBusyGrant.
