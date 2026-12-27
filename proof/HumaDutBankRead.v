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
Module BankRead.
(* 89888[8] is the CSR grant in the ROB event vector. 235497 is the
   pending write-buffer valid bit. Neither is a checker observation. *)
Definition grant st := bitSlice (word st 89888) 8 9 =? 1.
Definition idle old st i :=
  terminal st i = true -> grant old = true -> flag old 235497 = false.
Definition passive st i :=
  LoadDecode.accepted st = true -> CsrRead.nonwrite (LoadFetch.raw st i).
Definition checked j :=
  (28 <= j <= 32 \/ 34 <= j <= 36 \/ 42 <= j <= 44 \/ j=46 \/ 52<=j<=61)%nat.
Lemma grant_value d st :
  observed d st -> flag st 57254 = grant st && flag st 235497.
Proof.
  intro H. pose proof (RobFlags.bit_at d st H (Tap 89888 12 (Some 8) 297 954)
    ltac:(vm_compute;repeat constructor;discriminate)) as U.
  pose proof (tap_bit d st H 235497 848 856 ltac:(vm_compute;auto)) as V.
  apply (ReadRoute.bit_value d st).
  apply (compute _ _ H 57254 1 302 524 (VExprBinOp VBinBAnd
    (tap_expr 1 (Tap 89888 12 (Some 8) 297 954)) (node 235497)) _ ltac:(vm_compute;reflexivity)).
  change (ev d st (tap_expr 1 (Tap 89888 12 (Some 8) 297 954)) = value 1 (Z.b2z (grant st))) in U.
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
  unfold node in *. cbn [evalExpr]. unfold PhysicalGuard.read in V.
  rewrite U,V. destruct (grant st),(flag st 235497);reflexivity.
Qed.
Lemma quiet_fetch start env snapshots k :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  PhysicalGuard.active st -> passive st (lane (env k)) ->
  LoadDecode.accepted st = true -> quiet st.
Proof.
  intros L st Act P E. destruct (P E) as [Non Read].
  pose proof (LoadFetch.fetch _ _ _ _ L Act) as F. fold st in F. rewrite E in F.
  unfold lane in Non,Read. pose proof (LoadHistory.canonical st) as D. rewrite F in D.
  rewrite <- D in Non,Read.
  destruct (in_dec Z.eq_dec (decode st mod 2^32) [8307;12403;24691;28787]) as [Y|N].
  - destruct (at_edge _ _ _ _ L) as [d H]. apply (CsrRead.no_write st Y).
    apply (CsrRead.rs1 d st H Act Y). rewrite F. exact (Read Y).
  - apply other. cbn [In] in Non,N |- *. tauto.
Qed.
Lemma off st a : (LoadDecode.accepted st = true -> quiet st) -> enabled st a = false.
Proof.
  intro Q. unfold enabled,asserted. destruct (LoadDecode.accepted st);[|reflexivity].
  destruct (Q eq_refl) as (A & B & C & D & E & F). rewrite A,B,C,D,E,F.
  now rewrite andb_false_r.
Qed.
Lemma classify j :
  checked j -> HumaEmbed.fixed_id j \/ j = 28%nat \/ j = 32%nat \/
    (exists a, Unimplemented.address j = Some a) \/
    (exists c, BankPins.lookup j = Some c /\ registered j = Some (cs c)).
Proof.
  unfold checked. intros J. do 28 (destruct j;[lia|]).
  do 34 (destruct j;[
    first [left;unfold HumaEmbed.fixed_id;lia
          |right;left;reflexivity
          |right;right;left;reflexivity
          |right;right;right;left;eexists;reflexivity
          |right;right;right;right;eexists;split;reflexivity
          |lia]|]). lia.
Qed.
Theorem on_trace start env snapshots k :
  DutTrace.legal start env snapshots (S k) ->
  let old := fst (snapshots k) in let st := fst (snapshots (S k)) in
  let i := lane (env (S k)) in
  idle old st i -> passive st i ->
  forall j, checked j -> passes st j.
Proof.
  intros L old st i D P j J. assert (R : (28<=j<=61)%nat) by (unfold checked in J;lia).
  apply (when_active _ _ _ _ j L ltac:(lia)). intro A.
  pose proof (quiet_fetch _ _ _ _ L A P) as Q. fold st in Q.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [H V]].
  assert (Z0 : terminal st i = true -> flag old 57254 = false).
  { intro T. rewrite (grant_value p old H). destruct (grant old) eqn:G;[exact (D T G)|reflexivity]. }
  assert (B : passes st 28 /\ passes st 32).
  { apply (proj2 (CsrPrecise.readonly _ _ _ _ L A)). intro T.
    apply (proj1 (same_write p old H)). exact (CsrReadonly.held old (Z0 T)). }
  destruct (classify j J) as [Y|[->|[->|[[a U]|[c [F W]]]]]].
  - exact (HumaEmbed.identity_ports _ _ _ _ _ L Y).
  - exact (proj1 B).
  - exact (proj2 B).
  - refine (proj2 (CsrExact.exact_bank _ _ _ _ L A) _ j a U).
    intros n z K S. unfold effect. fold st. destruct (LoadDecode.accepted st) eqn:E;
      [pose proof (quiet_effect st (Q eq_refl)) as Y;unfold effect in Y;now rewrite E in Y|reflexivity].
  - apply (CsrRoute.on_trace _ _ _ _ _ _ L (validated _ _ W) ltac:(lia)).
    apply PhysicalCsr.transfer. apply (BankStep.transition_at _ _ _ _ _ _ _ _ L A W F).
    change (BankStep.agree old st i c). unfold BankStep.agree,CsrReadonly.write.
    rewrite (off st _ Q). destruct (terminal st i) eqn:E;[rewrite (Z0 eq_refl)|];exact I.
Qed.
End BankRead.
