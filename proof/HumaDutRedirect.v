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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut HumaDutModeTrace HumaDutModeRef HumaDutNpcRob.
Import ModeDut.
From Huma Require Import HumaDutModeEvent.
Module Redirect.
Import TrapCases TrapPriority RobFlags.
Definition returns k p ill irq flush :=
  let x := select k p ill irq flush in
  negb (rob k p ill irq flush) || conflict k p ill irq flush false ||
  negb (fired x 2 || fired x 3).
Definition cases k p := all (fun ill => all (fun irq => all (returns k p ill irq))).
Lemma checked :
  forallb (fun k => forallb (fun p => cases (Z.of_nat k) (Z.of_nat p)) (seq 0 8)) (seq 0 32) = true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque TrapPriority.select rob.
Lemma checked_at k p ill irq flush : 0<=k<32 -> 0<=p<8 ->
  returns k p ill irq flush = true.
Proof.
  intros K P.
  pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat k)
    (proj2 (in_seq 32 0 (Z.to_nat k)) ltac:(lia))) as X.
  pose proof (proj1 (forallb_forall _ _) X (Z.to_nat p)
    (proj2 (in_seq 8 0 (Z.to_nat p)) ltac:(lia))) as Y.
  rewrite !Z2Nat.id in Y by lia. exact (all_apply _ (all_apply _ (all_apply _ Y ill) irq) flush).
Qed.
Lemma weaken k p ill irq flush r :
  conflict k p ill irq flush r = false -> conflict k p ill irq flush false = false.
Proof.
  unfold conflict. rewrite andb_false_r,orb_false_l.
  destruct (negb irq && flush);cbn [andb];[|auto].
  rewrite orb_false_iff. tauto.
Qed.
Section Circuit.
Variables d old:State.
Hypothesis H:observed d old.
Lemma exclusive : TrapAgreement.mismatch old = false -> LdEnable.trap old = true ->
  TrapLogic.selected old 2 || TrapLogic.selected old 3 = false.
Proof.
  intros A T.
  pose proof (checked_at (kind old 0) (pages old) (on old 0 12) (CsrIrq.taken old) (flag old 89879)
    (proj1 (good_tap _ _ H 5 (row 0 0) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
    (proj1 (good_tap _ _ H 3 triple ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))) as Q.
  pose proof (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d old H)) as R.
  pose proof (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) as S.
  unfold returns in Q. unfold LdEnable.trap in T.
  rewrite <- R,S,T, <- (encoded d old H) in Q.
  unfold TrapAgreement.mismatch in A.
  rewrite (weaken _ _ _ _ _ _ A) in Q.
  apply negb_true_iff. exact Q.
Qed.
Lemma control : PhysicalGuard.read d old 158383
  (TrapLogic.selected old 2 || TrapLogic.selected old 3).
Proof.
  pose proof (bit_at _ _ H (TrapLogic.event 2) ltac:(vm_compute;repeat constructor;discriminate)) as X.
  pose proof (bit_at _ _ H (TrapLogic.event 3) ltac:(vm_compute;repeat constructor;discriminate)) as Y.
  apply (compute _ _ H 158383 1 302 530
    (VExprBinOp VBinLOr (tap_expr 1 (TrapLogic.event 2)) (tap_expr 1 (TrapLogic.event 3))) _
    ltac:(vm_compute;reflexivity)).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y.
  unfold TrapLogic.selected,TrapLogic.bit_set.
  destruct (pick old 1 (TrapLogic.event 2) =? 1),(pick old 1 (TrapLogic.event 3) =? 1);reflexivity.
Qed.
Definition vector st := if flag st 57020 then word st 57108 else word st 57112.
Definition chosen st :=
  if LdEnable.trap st then vector st
  else if ModeEvent.mret st then word st 235484
  else if ModeEvent.sret st then word st 235476
  else word st 158385.
Lemma path x : good d old 32 (node 382094) x ->
  TrapAgreement.mismatch old = false -> word old 331438 = chosen old.
Proof.
  intros X A.
  pose proof (LoadLogic.mux _ _ H 57113 360 97 32 57020 (node 57108) (node 57112) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 57108 32 359 97 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 57112 32 358 137 ltac:(vm_compute;auto))) as V.
  pose proof (LoadLogic.mux _ _ H 331435 360 464 32 89897 (node 57113) (node 158385) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (proj2 (CsrIrq.actual d old H)) V
    (PhysicalPc.get _ _ H 158385 32 268 61 ltac:(vm_compute;auto))) as T.
  pose proof (LoadLogic.mux _ _ H 57114 355 273 32 57101 (node 235484) (node 235476) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) (proj1 (proj2 (controls _ _ H)))
    (PhysicalPc.get _ _ H 235484 32 848 843 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 235476 32 848 835 ltac:(vm_compute;auto))) as E.
  pose proof (LoadLogic.mux _ _ H 331437 365 129 32 158383 (node 382094) (node 331435) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) control X T) as Y.
  pose proof (proj2 (LoadLogic.mux _ _ H 331438 378 32 32 158383 (node 57114) (node 331437) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) control E Y)) as Z.
  unfold ev,node in Z. cbn [evalExpr] in Z. fold (rd d old 331438) in Z.
  rewrite (proj2 (PhysicalPc.get _ _ H 331438 32 378 32 ltac:(vm_compute;auto))) in Z.
  injection Z as Z. rewrite Z. unfold chosen,vector. fold (LdEnable.trap old).
  destruct (LdEnable.trap old) eqn:F.
  - rewrite (exclusive A F). reflexivity.
  - pose proof (TrapAgreement.agreement d old H) as Q. rewrite A in Q.
    apply (proj1 (Bool.eqb_true_iff _ _)) in Q.
    rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (CsrIrq.actual d old H))) in Q.
    fold (LdEnable.trap old) in Q. rewrite F in Q.
    destruct (ModeEvent.normal d old H F) as [M S].
    rewrite Q,M,S. destruct (ModeEvent.mret old),(ModeEvent.sret old);reflexivity.
Qed.
End Circuit.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  TrapAgreement.mismatch st = false -> word st 331438 = chosen st.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
  assert (T : row_at inputs 8 1498 = Some (RV.Eqn 382094 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [B V]].
  exact (path d st H v (conj B (eq_trans (I _ _ _ T) V))).
Qed.
End Redirect.
