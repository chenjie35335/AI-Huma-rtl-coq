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
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutEpcStep HumaDutTvalStep HumaDutVector.
From Huma Require Import HumaDutIrqMasks HumaDutSeip.
From Huma Require Import HumaDutStatusStep.
Module IrqCoverage.
Definition pending := [33;37;38;39;47;49;50;51]%nat.
Definition covered n := negb (existsb (Nat.eqb n) pending).
Lemma count : List.length (filter covered (seq 0 71)) = 63%nat.
Proof. vm_compute;reflexivity. Qed.
Lemma aligned old : IrqSources.domain old = true -> IrqExact.aligned old.
Proof.
  unfold IrqSources.domain,irq_domain,IrqExact.aligned.
  destruct (any (IrqSources.mg old));[auto|].
  destruct (any (IrqSources.u old));[discriminate|auto].
Qed.
Theorem interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqSources.domain old = true ->
  (Vector.direct old \/ Vector.tv old mod 4 = 1) ->
  forall n, (n<71)%nat -> covered n = true -> passes st n.
Proof.
  intros L old st T D V n N C.
  pose proof (aligned old D) as R.
  assert (P : ~ List.In n pending).
  { intro I. unfold covered in C. apply negb_true_iff in C.
    assert (A : existsb (Nat.eqb n) pending = true).
    { apply existsb_exists. exists n. split;[exact I|apply Nat.eqb_refl]. }
    congruence. }
  cbn [pending List.In] in P.
  assert (K : Retirement.irq_port n \/ (n=27 \/ n=24 \/ n=40 \/ n=45 \/ n=41 \/ n=48)%nat)
    by (unfold Retirement.irq_port,BankRead.checked;lia).
  destruct K as [B|[->|[->|[->|[->|[->| ->]]]]]].
  - exact (IrqPolicy.interrupt _ _ _ _ L T n (or_introl B)).
  - apply (IrqPolicy.interrupt _ _ _ _ L T). right;left. exact (conj eq_refl R).
  - apply (IrqPolicy.interrupt _ _ _ _ L T). right;right. split;[reflexivity|].
    destruct V as [X|X];[left|right];auto.
  - exact (proj1 (CauseStep.ports _ _ _ _ L T D)).
  - exact (proj2 (CauseStep.ports _ _ _ _ L T D)).
  - exact (proj1 (TvalStep.ports _ _ _ _ L T R)).
  - exact (proj2 (TvalStep.ports _ _ _ _ L T R)).
Qed.
Definition with_epc n := covered n || Nat.eqb n 39 || Nat.eqb n 47.
Lemma count_epc : List.length (filter with_epc (seq 0 71)) = 65%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem aligned_interrupt start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqSources.domain old = true ->
  (Vector.direct old \/ Vector.tv old mod 4 = 1) -> EpcStep.even old ->
  forall n, (n<71)%nat -> with_epc n = true -> passes st n.
Proof.
  intros L old st T D V E n N C.
  destruct (EpcStep.ports _ _ _ _ L T (aligned old D)) as [M S].
  unfold with_epc in C. rewrite !orb_true_iff,!Nat.eqb_eq in C.
  destruct C as [[C| ->]| ->].
  - exact (interrupt _ _ _ _ L T D V _ N C).
  - exact (M (or_intror E)).
  - exact (S (or_intror E)).
Qed.
Definition with_masks n := with_epc n || Nat.eqb n 37 || Nat.eqb n 38 || Nat.eqb n 50 || Nat.eqb n 51.
Lemma count_masks : List.length (filter with_masks (seq 0 71)) = 69%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem except_status start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken old = true -> IrqSources.domain old = true ->
  (Vector.direct old \/ Vector.tv old mod 4 = 1) -> EpcStep.even old -> Seip.stable (env j) old ->
  forall n, (n<71)%nat -> n<>33%nat -> n<>49%nat -> passes st n.
Proof.
  intros L old st T D V E F n N X Y.
  destruct (IrqMasks.ports _ _ _ _ L T) as [[M A] G]. destruct (G F) as [S B].
  destruct (Nat.eq_dec n 37) as [->|Q];[exact S|].
  destruct (Nat.eq_dec n 38) as [->|R];[exact M|].
  destruct (Nat.eq_dec n 50) as [->|U];[exact A|].
  destruct (Nat.eq_dec n 51) as [->|W];[exact B|].
  apply (aligned_interrupt _ _ _ _ L T D V E n N).
  unfold with_epc,covered,pending. cbn [existsb].
  rewrite !orb_true_iff,negb_true_iff,!orb_false_iff,!Nat.eqb_eq,!Nat.eqb_neq. lia.
Qed.
(* Every premise refers to the source cycle. *)
Definition sufficient pins old :=
  CsrIrq.taken old = true /\ IrqSources.domain old = true /\
  (Vector.direct old \/ Vector.tv old mod 4 = 1) /\ EpcStep.even old /\ Seip.stable pins old.
Theorem all_ports start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  sufficient (env j) (fst (snapshots j)) ->
  PhysicalChecker.checked (fst (snapshots (S j))).
Proof.
  intros L [T [D [V [E F]]]]. apply PhysicalChecker.collect. intros n N.
  destruct (StatusStep.ports _ _ _ _ L T (aligned _ D)) as [M S].
  destruct (Nat.eq_dec n 33) as [->|X];[exact M|].
  destruct (Nat.eq_dec n 49) as [->|Y];[exact S|].
  exact (except_status _ _ _ _ L T D V E F _ N X Y).
Qed.
End IrqCoverage.
