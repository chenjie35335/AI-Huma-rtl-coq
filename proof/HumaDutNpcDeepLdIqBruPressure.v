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

From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.

Import StqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutStqFastTypeQBHeldLocked HumaDutStqFastGate HumaDutStqFastTypeQBFwdRoute HumaDutStqDataMerge.
From Huma Require Import HumaDutStqFastTypeQBWakeCover.

From Huma Require Import HumaDutNpcDeepLdIqBruRelay.
From Huma Require Import HumaDutNpcDeepLdIqStdPressure HumaDutNpcDeepLdIqStaPressure HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrComplete.
Module NpcDeepLdIqBruPressure.
Import StqFastGate StqFastTypeQBFwdRoute StqFastTypeQBHeldLocked LoadLogic.
Definition independent st a :=
 (forall i,(12<=i<16)%nat -> StqDataMerge.hit st a (feed i)=false).
Definition delayed st a i :=
 StqDataMerge.hit st a (feed i)=true /\
 ((i=18%nat /\ flag st 56890=true) \/ (i=20%nat /\ flag st 56756=true) \/
  (i=22%nat /\ flag st 56811=true) \/ (i=25%nat /\ flag st 56672=true)).
Lemma waiting init env s j a i :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQPlain.no_atomic s j -> independent (fst(s j)) a ->
 (4<=i<27)%nat -> StqDataMerge.hit (fst(s j)) a (feed i)=true -> ~priority (fst(s j)) i ->
 delayed (fst(s j)) a i.
Proof.
 intros L J N D T H F. split;[exact H|].
 destruct (lt_dec i 6).
 { destruct j as [|j];[lia|]. rewrite (NpcDeepLdIqBruRelay.excluded _ _ _ _ a i L ltac:(lia)) in H. discriminate. }
 destruct (lt_dec i 9).
 { destruct j as [|j];[lia|]. rewrite (NpcDeepLdIqStdPressure.excluded _ _ _ _ a i L ltac:(lia)) in H. discriminate. }
 destruct (lt_dec i 12).
 { destruct j as [|j];[lia|]. rewrite (NpcDeepLdIqStaPressure.excluded _ _ _ _ a i L N ltac:(lia)) in H. discriminate. }
 destruct (lt_dec i 16);[rewrite (D i ltac:(lia)) in H;discriminate|].
 destruct (Nat.eq_dec i 24) as [->|U0];[exfalso;exact (F (StqFastTypeQBWakeCsrComplete.priority _ _ _ _ _ L N J H))|].
 assert (U:i=16%nat \/ i=17%nat \/ i=18%nat \/ i=19%nat \/ i=20%nat \/ i=21%nat \/
   i=22%nat \/ i=23%nat \/ i=25%nat \/ i=26%nat) by lia.
 repeat destruct U as [->|U];try exact (False_rect _ (F I)).
 all: try (subst i;exact (False_rect _ (F I))).
 all: cbn [priority] in F;apply not_false_iff_true in F;auto 8.
Qed.
Lemma preserved after st a i :
 delayed st a i -> (flag after 236994=true -> carried after i) -> carried after i.
Proof.
 intros [_ [[-> _]|[[-> _]|[[-> _]|[-> _]]]]] X;
   destruct (flag after 236994) eqn:B;try exact (X eq_refl);
   cbn [carried];rewrite B;discriminate.
Qed.
Theorem retained init env s j a :
 DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) -> independent (fst(s(S j))) a ->
 (flag (fst(s(S(S j)))) 236994=true -> forall i,delayed (fst(s(S j))) a i -> carried (fst(s(S(S j)))) i) ->
 StqFastTypeQBWakeCover.retained s j a.
Proof.
 intros L N D K i I H P.
 pose proof (waiting _ _ _ _ _ _ L ltac:(lia) N D I H P) as W.
 exact (preserved _ _ _ _ W (fun R=>K R i W)).
Qed.
Theorem pressure init env s j a t :
 DutTrace.legal init env s j -> (0<j)%nat -> StqFastTypeQPlain.no_atomic s j -> independent (fst(s j)) a ->
 (forall i,delayed (fst(s j)) a i -> (S j<t)%nat) ->
 (flag (fst(s(S j))) 236994=true -> forall i,delayed (fst(s j)) a i -> carried (fst(s(S j))) i) ->
 StqFastTypeQBHeldWideTime.pressure s j a t.
Proof.
 intros L J N D Y K i I H P. pose proof (waiting _ _ _ _ _ _ L J N D I H P) as W.
 split;[exact (Y i W)|exact (preserved _ _ _ _ W (fun R=>K R i W))].
Qed.
End NpcDeepLdIqBruPressure.
