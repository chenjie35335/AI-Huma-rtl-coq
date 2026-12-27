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
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
Module TrapNext.
Import TrapLogic.
Lemma privilege_step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  mode st = if flag old 2 then next_mode old else 3.
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  pose proof (EdgeRetire.capture _ _ _ 235493 2 323834 848 852 383 746 P U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  fold st old in C.
  pose proof (DutEdge.previous _ _ _ _ L) as Q.
  destruct (DutInput.at_edge _ _ _ _ Q) as [d [H [I D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (X:PhysicalGuard.read d old 2 (flag old 2)).
  { assert (z=0 \/ z=1) as [->| ->] by lia.
    - rewrite (ReadRoute.bit_value d old 2 false R). exact R.
    - rewrite (ReadRoute.bit_value d old 2 true R). exact R. }
  assert (Three: good d old 2 (RV.lit 2 3) 3) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H 323834 383 746 2 2 (node 323846) (RV.lit 2 3)
    _ _ 3 ltac:(vm_compute;reflexivity) ltac:(lia) X
    (PhysicalPc.get d old H 323846 2 381 584 ltac:(vm_compute;auto)) Three) as M.
  assert (W : mode st = word old 323834) by (unfold mode,word;rewrite C;reflexivity).
  rewrite W,(ModeDut.value2 d old _ _ M). pose proof (ModeTrace.privilege _ _ _ _ Q) as T. fold old in T. now rewrite T.
Qed.
Import StatusBits StatusData StatusGate.
Local Open Scope Z_scope.
Definition safe (x:Z) := Z.testbit x 12 = true -> Z.testbit x 11 = true.
Definition valid st := TrapLogic.mode st <> 2 /\ safe (word st 235490).
Definition write_ok st := flag st 57375 = true -> safe (word st 57382).
Lemma safe_machine x m a b : 0 <= m < 4 -> m <> 2 -> safe (machine x m a b).
Proof.
  intros M N. unfold safe.
  assert (Y:forall i, i=11 \/ i=12 -> Z.testbit (machine x m a b) i = Z.testbit m (i-11)).
  { intros i [->| ->];unfold machine;status_bit. }
  rewrite (Y 12 ltac:(auto)), (Y 11 ltac:(auto)).
  assert (m=0 \/ m=1 \/ m=3) as [->|[->| ->]] by lia; trivial; discriminate.
Qed.
Lemma safe_supervisor x m a b : safe x -> safe (supervisor x m a b).
Proof.
  unfold safe,supervisor.
  assert (Y:forall i, i=11 \/ i=12 ->
    Z.testbit (supervisor x m a b) i = Z.testbit x i).
  { intros i [->| ->];unfold supervisor;status_bit. }
  unfold supervisor in Y. rewrite (Y 12 ltac:(auto)), (Y 11 ltac:(auto)). trivial.
Qed.
Lemma safe_mpp d old : observed d old -> safe (word old 235490) -> pick old 2 mpp <> 2.
Proof.
  intros H P E.
  change (field (word old 235490) 11 2 = 2) in E.
  pose proof (field_bit (word old 235490) 11 2 1 ltac:(lia) ltac:(lia)) as A.
  pose proof (field_bit (word old 235490) 11 2 0 ltac:(lia) ltac:(lia)) as B.
  rewrite E in A,B. discriminate (eq_trans B (P (eq_sym A))).
Qed.
Lemma mode_valid d old : observed d old -> valid old -> next_mode old <> 2.
Proof.
  intros H [M X]. unfold next_mode. destruct (flag old 57020),(flag old 57029);try discriminate.
  destruct (selected old 2);[exact (safe_mpp _ _ H X)|].
  destruct (selected old 3);[|exact M].
  pose proof (proj1 (good_tap d old H 1 spp ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))).
  lia.
Qed.
Lemma zero : safe 0.
Proof. discriminate. Qed.
Lemma safe_if b x y : safe x -> safe y -> safe (if b:bool then x else y).
Proof. destruct b;auto. Qed.
Section Circuit.
Variables d old : State.
Hypothesis H : observed d old.
Local Notation G := (good d old 32).
Lemma either k p n a b x y :
  row_at cells p n = Some (assignment k 32 (VExprBinOp VBinBOr (node a) (node b))) ->
  G (node a) x -> G (node b) y -> safe x -> safe y ->
  exists w, G (node k) w /\ safe w.
Proof.
  intros T X Y A B.
  destruct X as [X Xv], Y as [Y Yv].
  exists (Z.lor x y). split.
  - apply (CsrWrite.drive _ _ H _ _ _ _ _ T).
    + exact (ArbMerge.bound _ _ X Y).
    + unfold ev in *. cbn [evalExpr]. rewrite Xv,Yv.
      change (value 32 (Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32)) = value 32 (Z.lor x y)).
      rewrite !Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
  - unfold safe. rewrite !Z.lor_spec, !orb_true_iff. unfold safe in *. tauto.
Qed.
Lemma automatic : valid old -> exists w, G (node 57131) w /\ safe w.
Proof.
  intros [L X].
  destruct (ModeDut.controls d old H) as [S [U V]].
  pose proof (gated _ _ H 57124 346 63 57020 msave _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 57020 343 16 ltac:(vm_compute;auto)) (ms _ _ H)) as A.
  pose proof (gated _ _ H 57126 352 192 57099 ssave _ _ ltac:(vm_compute;reflexivity) S (ss _ _ H)) as B.
  pose proof (gated _ _ H 57128 355 275 57101 mrestore _ _ ltac:(vm_compute;reflexivity) U (mr _ _ H)) as C.
  pose proof (gated _ _ H 57130 356 163 57105 srestore _ _ ltac:(vm_compute;reflexivity) V (sr _ _ H)) as D.
  pose proof (proj1 (PhysicalPc.get _ _ H 235493 2 848 852 ltac:(vm_compute;auto))) as R.
  destruct (either 57127 355 270 57124 57126 _ _ ltac:(vm_compute;reflexivity) A B
    (safe_if _ _ _ (safe_machine _ _ _ _ R L) zero)
    (safe_if _ _ _ (safe_supervisor _ _ _ _ X) zero)) as [z [Z0 W]].
  destruct (either 57129 356 161 57127 57128 _ _ ltac:(vm_compute;reflexivity) Z0 C W
    (safe_if _ _ _ (safe_machine _ 0 _ _ ltac:(lia) ltac:(lia)) zero)) as [a [E F]].
  exact (either 57131 357 306 57129 57130 _ _ ltac:(vm_compute;reflexivity) E D F
    (safe_if _ _ _ (safe_supervisor _ _ _ _ X) zero)).
Qed.
End Circuit.
Section Status.
Variables d old: State.
Hypothesis H : observed d old.
Local Notation G := (good d old 32).
Lemma normal_update : valid old -> write_ok old ->
  exists w, G (node 323629) w /\ safe w.
Proof.
  intros V W. destruct (automatic d old H V) as [x [X Y]].
  pose proof (PhysicalPc.get d old H 235490 32 848 849 ltac:(vm_compute;auto)) as Q.
  pose proof (tap_bit d old H 57123 356 162 ltac:(vm_compute;auto)) as T.
  pose proof (tap_bit d old H 57375 309 62 ltac:(vm_compute;auto)) as C.
  pose proof (gate_or d old H 57383 357 305 57123 57375 _ _ ltac:(vm_compute;reflexivity) T C) as A.
  pose proof (LoadLogic.mux d old H 323634 358 135 32 57123 (node 57131) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) T X Q) as M.
  pose proof (LoadLogic.mux d old H 323633 359 94 32 57375 (node 57382) (node 323634)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) C
    (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) M) as N.
  pose proof (LoadLogic.mux d old H 323629 360 94 32 57383 (node 323633) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) A N Q) as R.
  eexists;split;[exact R|]. apply safe_if;[|exact (proj2 V)].
  destruct (flag old 57375) eqn:F;[exact (W F)|]. exact (safe_if _ _ _ Y (proj2 V)).
Qed.
Lemma update b z : PhysicalGuard.read d old 2 b -> G (node 379610) z ->
  (b=true -> valid old /\ write_ok old) ->
  exists w, G (node 323632) w /\ safe w.
Proof.
  intros R Z K.
  assert (A:exists w, G (node 323629) w /\ (b=true -> safe w)).
  { destruct b.
    - destruct (K eq_refl) as [P W]. destruct (normal_update P W) as [x [X Y]].
      exists x;auto.
    - exists (word old 323629). split;[exact (PhysicalPc.get d old H 323629 32 360 94 ltac:(vm_compute;auto))|discriminate]. }
  destruct A as [x [X Y]].
  pose proof (LoadLogic.mux d old H 323630 360 461 32 2 (node 323629) (node 379610)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R X Z) as M.
  assert (O:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H 323632 365 127 32 2 (node 323630) (RV.lit 32 0)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R M O) as N.
  eexists;split;[exact N|]. destruct b;[apply Y;reflexivity|exact zero].
Qed.
End Status.
Lemma step start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  (DutTrace.signal (env j) reset_n_id 1 1 -> valid old /\ write_ok old) ->
  valid st.
Proof.
  intros L old st K.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  assert (T : row_at inputs 7 1264 = Some (RV.Eqn 379610 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  assert (X : good d old 32 (node 379610) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (E : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity. }
  destruct E as [b ->].
  assert (W : b=true -> valid old /\ write_ok old).
  { intros ->. exact (K (conj B Z)). }
  split.
  - pose proof (privilege_step _ _ _ _ L) as Q. fold st old in Q.
    rewrite Q,(ReadRoute.bit_value d old 2 b R).
    destruct b;[exact (mode_valid d old H (proj1 (W eq_refl)))|discriminate].
  - destruct (update d old H b v R X W) as [w [J M]].
    pose proof (EdgeRetire.capture p old st 235490 32 323632 848 849 365 127 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
    unfold word. rewrite C,(WbBase.observed_pin _ _ _ _ _ (proj2 J)). exact M.
Qed.
Definition prefix_ok env (snapshots:nat -> IFF) j :=
  forall k, (k<j)%nat -> DutTrace.signal (env k) reset_n_id 1 1 -> write_ok (fst (snapshots k)).
Theorem reachable start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  prefix_ok env snapshots (S j) -> valid (fst (snapshots (S j))).
Proof.
  induction j as [|j IH]; intros L W;apply (step _ _ _ _ L);intro R.
  - destruct L as (m & ins & outs & rows & M & I & O & V & B & X & A).
    discriminate (Retire.unique _ _ _ _ _ R X).
  - split;[apply (IH (DutEdge.previous _ _ _ _ L));intros k K;apply W;lia|exact (W (S j) ltac:(lia) R)].
Qed.
Definition xret_fault st :=
  negb (CsrIrq.taken st) && flag st 89879 &&
   (((RobFlags.kind st 0 =? 14) || (RobFlags.kind st 0 =? 15)) &&
     (TrapCases.pf (TrapPriority.pages st) || RobFlags.on st 0 12)).
Lemma reduced st : valid st -> TrapAgreement.mismatch st = xret_fault st.
Proof.
  intros [V _]. unfold TrapAgreement.mismatch,TrapCases.conflict.
  rewrite (proj2 (Z.eqb_neq _ _) V), andb_false_r, orb_false_l. reflexivity.
Qed.
Theorem diagnostic start env snapshots j :
  DutTrace.legal start env snapshots j ->
  prefix_ok env snapshots j ->
  let st := fst (snapshots j) in
  DutTrace.guarded st (nth 113 assert_ports (0,0)) <->
    (DutTrace.signal (env j) reset_n_id 1 1 -> xret_fault st = false).
Proof.
  intros L W st. unfold st. rewrite (TrapAgreement.on_trace _ _ _ _ L).
  destruct j as [|j].
  - destruct L as (m & ins & outs & rows & M & I & O & V & B & X & A).
    split;intros _ R;discriminate (Retire.unique _ _ _ _ _ R X).
  - rewrite (reduced _ (reachable _ _ _ _ L W)). reflexivity.
Qed.
End TrapNext.
