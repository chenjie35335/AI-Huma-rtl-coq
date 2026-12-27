From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapPriority HumaDutTrapCases HumaDutTrapRoute
  HumaDutRobWrite HumaDutRetire HumaDutInput.
Module TrapAgreement.
Import RobFlags TrapLogic TrapCases TrapPriority.
Local Opaque TrapPriority.select csr conflict.
Definition mismatch st := conflict (kind st 0) (pages st) (on st 0 12)
  (CsrIrq.taken st) (flag st 89879) (mode st =? 2).
Lemma page_slice st i : 0<=i<3 ->
  Z.testbit (pages st) i = on st 0 (i+13).
Proof.
  intro N. unfold pages,triple,on,row. cbn [pick offset key].
  rewrite Reclaim.extract by lia.
  unfold bitSlice. rewrite Z.land_spec,Z.shiftr_spec by lia.
  change (Z.lnot (Z.shiftl (-1) (13+3-13))) with (Z.ones 3).
  rewrite Z.ones_spec_low by lia. now rewrite andb_true_r.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma exception :
  B 89897 (rob (kind st 0) (pages st) (on st 0 12) (CsrIrq.taken st) (flag st 89879)).
Proof.
  pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 89894 250 235 ltac:(vm_compute;auto)) as F.
  pose proof (tap_bit _ _ H 89877 218 289 ltac:(vm_compute;auto)) as E.
  pose proof (proj1 (CsrIrq.actual _ _ H)) as I.
  pose proof (CsrIrq.lor d st H 89895 251 83 89894 58447 _ _ ltac:(vm_compute;reflexivity) F I) as Y.
  pose proof (CsrIrq.lor d st H 89896 266 46 89895 89877 _ _ ltac:(vm_compute;reflexivity) Y E) as Z.
  pose proof (CsrIrq.land d st H 89897 288 72 89879 89896 _ _ ltac:(vm_compute;reflexivity) X Z) as W.
  unfold rob,pf. rewrite !page_slice by lia.
  change (B 89897 (CsrIrq.taken st ||
    (flag st 89879 && (exceptions st 0 || (kind st 0 =? 10))))).
  rewrite <- (control_logic d st H), <- (RobWrite.ebreak d st H).
  destruct (CsrIrq.taken st) eqn:T.
  - pose proof (proj2 (CsrIrq.actual _ _ H)) as A. rewrite T in A. exact A.
  - now rewrite orb_false_r in W.
Qed.
Lemma agreement :
  Bool.eqb (flag st 57100) (flag st 89897) = negb (mismatch st).
Proof.
  rewrite (ReadRoute.bit_value _ _ _ _ (TrapRoute.routed _ _ H)),
    (ReadRoute.bit_value _ _ _ _ exception).
  assert (C : causes st = csr (word st 89888) (CsrIrq.taken st) (mode st =? 2)) by reflexivity.
  rewrite C,(encoded _ _ H).
  apply exact_cases.
  - exact (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  - exact (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
Qed.
Lemma predicate : B 200425 (negb (mismatch st)).
Proof.
  rewrite <- agreement.
  pose proof (tap_bit _ _ H 57100 346 62 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 89897 288 72 ltac:(vm_compute;auto)) as Y.
  apply (compute d st H 200425 1 348 241 (test (node 57100) (node 89897)) _ ltac:(vm_compute;reflexivity)).
  unfold ev,node,test,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X,Y.
  rewrite X,Y. destruct (flag st 57100),(flag st 89897);reflexivity.
Qed.
Lemma report g n k b : row_at outputs 0 n = Some (eqn g (node k)) ->
  B k b -> DutTrace.signal st g 1 (Z.b2z b).
Proof.
  intros T X. split;[destruct b;cbn;lia|].
  apply (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) T eq_refl (output_decl _ _ H _ _ _ T)).
  exact (resize_same d st 1 (node k) (Z.b2z b) ltac:(lia) ltac:(destruct b;cbn;lia) X).
Qed.
End Circuit.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  DutTrace.guarded st (nth 113 assert_ports (0,0)) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> mismatch st = false).
Proof.
  intros L st. change ((DutTrace.signal st 364898 1 1 -> DutTrace.signal st 364899 1 1) <-> (DutTrace.signal (env j) reset_n_id 1 1 -> mismatch st = false)).
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]]. fold st in H.
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (Y : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct Y as [b ->].
  assert (R : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (G : PhysicalGuard.read d st 335304 b).
  { apply (compute _ _ H 335304 1 12 1243
      (VExprCond (node 2) (RV.lit 1 1) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. rewrite R. destruct b;reflexivity. }
  pose proof (report d st H 364898 226 335304 b ltac:(vm_compute;reflexivity) G) as A.
  pose proof (report d st H 364899 227 200425 _ ltac:(vm_compute;reflexivity) (predicate d st H)) as P.
  assert (U : DutTrace.signal (env j) reset_n_id 1 (Z.b2z b)) by exact (conj B Z).
  split.
  - intros F Q. destruct b;[|discriminate (Retire.unique _ _ _ _ _ Q U)].
    specialize (F A). destruct (mismatch st);[discriminate (Retire.unique _ _ _ _ _ P F)|reflexivity].
  - intros F Q. destruct b;[|discriminate (Retire.unique _ _ _ _ _ Q A)].
    rewrite (F U) in P. exact P.
Qed.
End TrapAgreement.
