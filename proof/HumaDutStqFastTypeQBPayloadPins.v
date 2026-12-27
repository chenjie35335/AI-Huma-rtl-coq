From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutStqArray HumaDutStq HumaDutStqWrite HumaDutStqUpdate
  HumaDutSqNextPins HumaDutResultCheck.
Import Stq StqWrite StqArray.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
Module StqFastTypeQBPayloadPins.

Import StqUpdate SqNextPins.
Definition verified f q :=
 latch f q 21 7 /\ latch f q 3 5 /\
 route_eq f (b7 (route q)) 1 (VExprBinOp VBinBOr (ref (old q 21)) (ref (sta (port_at q)))) /\
 route_eq f (b5 (route q)) 1 (VExprBinOp VBinBOr (ref (old q 3)) (ref (std (port_at q)))).

Definition latch_b (f:ResultCheck.lookup_fn) q d o :=
 let a := old q d in
 (id a =? base q + d) &&
 match f (pg a) (ix a) with
 | Some (RV.Eqn j u true None x) =>
   (j =? id a) && (u =? 1) && ResultCheck.same x (RV.resize 1 (slice (bundle (route q)) 8 o 1))
 | _ => false end.
Lemma latch_sound f q d o : latch_b f q d o=true -> latch f q d o.
Proof.
 unfold latch_b,latch,member. cbv zeta.
 rewrite andb_true_iff,Z.eqb_eq. intros [A B].
 destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq in B. destruct B as [[-> ->] C].
 rewrite (ResultCheck.sound _ _ C). auto.
Qed.
Definition row_b (f:ResultCheck.lookup_fn) p w e :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u false None x) =>
   (j =? id p) && (u =? w) && ResultCheck.same x (RV.resize w e)
 | _ => false end.
Lemma row_sound f p w e : row_b f p w e=true -> route_eq f p w e.
Proof.
 unfold row_b,route_eq,assignment.
 destruct (f _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Local Definition checked_b f q :=
 latch_b f q 21 7 && latch_b f q 3 5 &&
 row_b f (b7 (route q)) 1 (VExprBinOp VBinBOr (ref (old q 21)) (ref (sta (port_at q)))) &&
 row_b f (b5 (route q)) 1 (VExprBinOp VBinBOr (ref (old q 3)) (ref (std (port_at q)))).

Local Lemma checked_sound f q : checked_b f q=true -> verified f q.
Proof.
 unfold checked_b,verified. rewrite !andb_true_iff. intro H.
 repeat match goal with H : _ /\ _ |- _ => destruct H end.
 repeat first [apply latch_sound;assumption|apply row_sound;assumption|apply conj].
Qed.
Local Lemma checked_list f ns :
 forallb (fun n=>checked_b f (Z.of_nat n)) ns = true ->
 fold_right (fun n P => verified f (Z.of_nat n) /\ P) True ns.
Proof.
 induction ns as [|n ns IH];cbn [forallb fold_right];auto.
 rewrite andb_true_iff. intros [A B]. exact (conj (checked_sound _ _ A) (IH B)).
Qed.
Definition tested ns := fold_right (fun n P => verified cache (Z.of_nat n) /\ P) True ns.
Lemma all_checked : tested (seq 0 64).
Proof. unfold tested. apply checked_list. vm_compute;reflexivity. Qed.
Lemma compatible (f g:nat -> nat -> option RV.equation) q :
  (forall p n, f p n = g p n) -> verified f q -> verified g q.
Proof.
  intros E C. unfold verified,latch,member,route_eq in C |- *.
  repeat rewrite E in C. exact C.
Qed.
Lemma valid q : 0 <= q < 64 -> verified (row_at cells) q.
Proof.
  intro Q.
  assert (C : verified cache q).
  { assert (N : In (Z.to_nat q) (seq 0 64)) by (apply in_seq;lia).
    pose proof all_checked as K. revert N K. generalize (seq 0 64).
    induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
    - rewrite E,Z2Nat.id in P by lia. exact P.
    - now apply IH. }
  exact (compatible _ _ _ cached C).
Qed.

End StqFastTypeQBPayloadPins.
