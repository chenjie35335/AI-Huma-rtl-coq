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
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutNpcNextCache.
From Huma Require Import HumaDutPipelineOverlap HumaDutNpcDeepLdWires.
Module PipelineWriteDc.
Import ReadZero NpcBankCheck NpcDeepLdEval PipelineOverlap NpcDeepLdWires.
Definition command st q := flag st (id (lane q 0%nat))=true /\ code st (lane q 17%nat)=4.
Definition returned st q := flag st (id (lane q 1%nat)).
Lemma linked : forallb (fun n=>let q:=Z.of_nat n in
 (id (lane q 6%nat)=?id (wires q 32%nat)) && (id (lane q 1%nat)=?id (wires q 28%nat))) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma linked_q q:0<=q<64 -> id (lane q 6%nat)=id (wires q 32%nat) /\ id (lane q 1%nat)=id (wires q 28%nat).
Proof.
 intro Q. pose proof (proj1 (forallb_forall _ _) linked (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 cbv beta zeta in T. rewrite Z2Nat.id,andb_true_iff,!Z.eqb_eq in T by lia. exact T.
Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma row p: verify (ResultCheck.cache PipelineOverlap.mask) p=true ->
 flag st (id (p 0%nat))=true -> code st (p 17%nat)=4 -> same d st 3 (p 6%nat).
Proof.
 intros C A B. unfold verify in C. rewrite !andb_true_iff in C.
 destruct C as [[[[[[[[[[[[[[[[[[[[[[a b] c] D0] e] f] g] h] i] j] k] l] m] n] o] P] Q] R] S] T] D1] V] X].
 pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ D0)) as Z0.

 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ a)) as F. rewrite A in F.
 destruct (U _ _ _ (NpcNextCache.input_ok _ (NpcNextCache.cache_ok _ _) _ g)) as [v G].
 pose proof (width_ok _ _ _ e) as D.
 assert (Y:0<=code st (p 17%nat)<8) by (unfold code;change (0<=bitSlice (word st (id (p 17%nat))) 12 15<2^(15-12));apply bitSlice_bounds;lia).
 pose proof (priority _ _ H _ _ _ _ _ _ _ _ _ _ _ (drive_ok _ _ _ _ m) G Z0 Y
  (flag3 _ _ H _ _ 2 D ltac:(lia) n) (flag3 _ _ H _ _ 3 D ltac:(lia) o) (flag3 _ _ H _ _ 4 D ltac:(lia) P)
  (flag3 _ _ H _ _ 5 D ltac:(lia) Q) (flag3 _ _ H _ _ 1 D ltac:(lia) R)) as W.
 pose proof (active _ _ H U _ _ _ _ _ (drive_ok _ _ _ _ l) F W f) as Z1.
 pose proof (mux _ _ H _ _ _ 4 _ _ _ true _ _ (drive_ok _ _ _ _ k) ltac:(lia) F Z1 Z0) as Z3.
 cbn beta iota in Z3. rewrite B in Z3. exact Z3.
Qed.
Lemma stage q:0<=q<64 -> command st q -> same d st 3 (wires q 32%nat).
Proof.
 intros Q [A B]. assert (V:verify (ResultCheck.cache PipelineOverlap.mask) (lane q)=true).
 { pose proof PipelineOverlap.checked as C. cbv zeta in C. rewrite forallb_forall in C.
   specialize (C (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in C by lia. }
 destruct (row _ V A B) as [X Y].
 split;[exact X|]. unfold op. rewrite <-(proj1 (linked_q _ Q)). exact Y.
Qed.
End Logic.
End PipelineWriteDc.
