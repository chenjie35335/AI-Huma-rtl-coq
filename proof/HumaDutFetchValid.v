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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
Module FetchValid.
Definition ftq_fault i := Tap (key (FetchLine.ftq i)) 447 (Some 394) 250 (249+17*i).
Definition fault st i := pick st 1 (ftq_fault i) =? 1.
Definition data i := nth i [177212;177230;177246;177264;177282;177300;177319;177335] 0.
Definition guard i := nth i [177217;177233;177249;177268;177286;177305;177322;177339] 0.
Definition cert i :=
  proper 1 (MemoryValid.lane i) /\ proper 1 (ftq_fault i) /\
  row_at cells 251 (109+29*i) = Some (assignment (data i-1) 1
    (VExprUniOp VUniNot (tap_expr 1 (ftq_fault i)))) /\
  row_at cells 302 (826+i) = Some (assignment (guard i) 1
    (Dest.conjunction (tap_expr 1 (MemoryValid.lane i)) 177338)) /\
  row_at cells 306 (482+3*i) = Some (assignment (data i) 1
    (Dest.conjunction (node (guard i)) (data i-1))) /\
  row_at cells 846 (200+35*i) = Some (EdgeRetire.register (232166+35*Z.of_nat i) 1 (data i)).
Lemma table i : (i<8)%nat -> cert i.
Proof. do 8 (destruct i; [intro;vm_compute;repeat constructor;discriminate|]). lia. Qed.
Lemma sampled st i : (i<8)%nat -> source st i pav = word st (232166+35*Z.of_nat i).
Proof. do 8 (destruct i; [intro;reflexivity|]). lia. Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma live i : proper 1 (MemoryValid.lane i) -> rd d st 2 = value 1 1 ->
  EdgeRetire.rob_valid st i = 1 -> ev d st (tap_expr 1 (MemoryValid.lane i)) = value 1 1.
Proof.
  intros T R V. destruct (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as [D X].
  pose proof (EdgeRetire.masked_value _ _ true _ H R D X) as W.
  rewrite (proj1 (typed _ _ H 298 1056 173650 8 ltac:(vm_compute;auto))) in W.
  assert (Y : word st 173650 = word st 58583) by (unfold word at 1;rewrite W;reflexivity).
  pose proof (proj2 (good_tap _ _ H 1 _ ltac:(lia) T)) as M.
  change (ev d st (tap_expr 1 (MemoryValid.lane i)) = value 1 (bitSlice (word st 173650) (Z.of_nat i) (Z.of_nat i+1))) in M.
  unfold EdgeRetire.rob_valid in V. now rewrite Y,V in M.
Qed.
Lemma data_ok i : cert i -> rd d st 2 = value 1 1 -> EdgeRetire.rob_valid st i = 1 ->
  rd d st (data i) = value 1 (Z.b2z (negb (CsrIrq.taken st) && negb (fault st i))).
Proof.
  intros (T & P & X & Y & Z & _) R V.
  pose proof (proj1 (CsrIrq.actual _ _ H)) as A.
  assert (N : rd d st 177338 = value 1 (Z.b2z (negb (CsrIrq.taken st)))).
  { apply (compute _ _ H 177338 1 121 364 (VExprUniOp VUniNot (node 58447)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A. rewrite A.
    destruct (CsrIrq.taken st);reflexivity. }
  assert (F : rd d st (data i-1) = value 1 (Z.b2z (negb (fault st i)))).
  { apply (compute _ _ H _ _ _ _ _ _ X). pose proof (RobFlags.bit_at _ _ H _ P) as B.
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr]. rewrite B. unfold fault. destruct (_ =? _);reflexivity. }
  pose proof (Dest.combine _ _ H _ _ _ _ _ true _ Y (live _ T R V) N) as B.
  exact (Dest.combine _ _ H _ _ _ _ _ _ _ Z B F).
Qed.
End Logic.
Theorem previous start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
  Priority.event (env j) (env (S j)) old i ->
  source st i pav = Z.b2z (negb (CsrIrq.taken old) && negb (fault old i)).
Proof.
  intros L N old st [_ [R V]]. pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  destruct (DutInput.at_edge _ _ _ _ Prev) as [d [H [A D]]].
  pose proof (table i N) as T. destruct T as (_ & _ & _ & _ & E & U).
  pose proof (data_ok d old H i (table i N) (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)) V) as Z.
  assert (G : located 306 (482+3*i) (data i) 1) by (unfold located;rewrite E;split;reflexivity).
  rewrite (proj1 (typed d old H _ _ _ _ G)) in Z.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P Q]].
  pose proof (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ P Q U G ltac:(lia)) as C.
  fold old st in C. rewrite sampled by exact N. unfold word. now rewrite C,Z.
Qed.
End FetchValid.
