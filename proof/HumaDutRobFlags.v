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
Module RobFlags.
Record faults := Faults { a:pin; b:pin; c:pin; kind9:pin; fault:pin }.
Record setup := Setup { flags:faults; clear:pin; ready:pin }.
Definition row i o := Tap (Dest.row i) 147 (Some o) 217 (42+i).
Definition field i o := tap_expr 1 (row i o).
Definition on st i o := pick st 1 (row i o) =? 1.
Definition kind st i := pick st 5 (row i 0).
Definition exceptions st i := on st i 15 || on st i 14 || on st i 13 || on st i 12 || (kind st i =? 9).
Definition retire st i := EdgeRetire.rob_valid st i =? 1.
Definition allowed st i := (retire st i && on st i 85) && negb (exceptions st i).
Definition ok i f :=
  drives (a f) 1 (VExprBinOp VBinBOr (field i 15) (field i 14)) /\
  drives (b f) 1 (VExprBinOp VBinBOr (refpin (a f)) (field i 13)) /\
  drives (c f) 1 (VExprBinOp VBinBOr (refpin (b f)) (field i 12)) /\
  drives (kind9 f) 1 (test (tap_expr 5 (row i 0)) (RV.lit 5 9)) /\
  drives (fault f) 1 (VExprBinOp VBinBOr (refpin (c f)) (refpin (kind9 f))).
Definition mask i := Tap 58583 8 (Some (Z.of_nat i)) 296 549.
Definition valid i s :=
  let f := flags s in ok i f /\
  drives (clear s) 1 (VExprUniOp VUniNeg (RV.resize 1 (refpin (fault f)))) /\
  drives (ready s) 1 (VExprBinOp VBinBAnd (tap_expr 1 (mask i)) (field i 85)) /\
  row_at cells 302 (851+i) = Some (PhysicalGuard.gate (Reclaim.before i) (id (ready s)) (id (clear s))).
Definition control := Faults (P 89890 218 295) (P 89891 222 266) (P 89892 247 156)
  (P 89893 218 296) (P 89894 250 235).
Definition lane i := nth i [
  Setup (Faults (P 183136 218 389) (P 183146 225 1) (P 183156 247 176) (P 183166 218 390) (P 183175 250 250)) (P 183187 251 113) (P 183183 298 1065);
  Setup (Faults (P 183205 218 790) (P 183208 228 1) (P 183213 247 199) (P 183216 218 791) (P 183221 250 267)) (P 183229 251 142) (P 183228 298 1066);
  Setup (Faults (P 183250 219 174) (P 183252 231 1) (P 183257 247 222) (P 183260 219 175) (P 183264 250 284)) (P 183276 251 171) (P 183271 298 1067);
  Setup (Faults (P 183293 219 579) (P 183298 234 1) (P 183304 247 245) (P 183310 219 580) (P 183311 250 301)) (P 183324 251 200) (P 183318 298 1068);
  Setup (Faults (P 183344 220 0) (P 183348 237 1) (P 183352 247 268) (P 183355 220 1) (P 183360 250 318)) (P 183374 251 229) (P 183368 298 1069);
  Setup (Faults (P 183383 220 409) (P 183384 240 1) (P 183387 247 291) (P 183393 220 410) (P 183399 250 335)) (P 183421 251 258) (P 183414 298 1070);
  Setup (Faults (P 183441 220 820) (P 183447 243 1) (P 183452 247 314) (P 183459 220 821) (P 183464 250 352)) (P 183482 251 287) (P 183476 298 1071);
  Setup (Faults (P 183502 221 257) (P 183507 246 1) (P 183508 247 337) (P 183510 221 258) (P 183513 250 369)) (P 183542 251 316) (P 183532 298 1072)] (Setup control (P 0 0 0) (P 0 0 0)).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma bit_at t : proper 1 t -> E (tap_expr 1 t) = value 1 (Z.b2z (pick st 1 t =? 1)).
Proof.
  intro T. destruct (good_tap _ _ H 1 t ltac:(lia) T) as [X Y]. rewrite Y.
  change (0<=pick st 1 t<2) in X. assert (pick st 1 t=0 \/ pick st 1 t=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma field_at i o : (i<8)%nat -> 0<=o<147 -> E (field i o) = value 1 (Z.b2z (on st i o)).
Proof.
  intros I O. apply bit_at. split;[do 8 (destruct i;[vm_compute;auto|]);lia|cbn;lia].
Qed.
Lemma either p lhs rhs x y :
  drives p 1 (VExprBinOp VBinBOr lhs rhs) -> E lhs = value 1 (Z.b2z x) ->
  E rhs = value 1 (Z.b2z y) -> B (id p) (x || y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma fault_logic i f : (i<8)%nat -> ok i f -> B (id (fault f)) (exceptions st i).
Proof.
  intros I (A & B0 & C & D & F).
  pose proof (either _ _ _ _ _ A (field_at i 15 I ltac:(lia)) (field_at i 14 I ltac:(lia))) as X.
  pose proof (either _ _ _ _ _ B0 X (field_at i 13 I ltac:(lia))) as Y.
  pose proof (either _ _ _ _ _ C Y (field_at i 12 I ltac:(lia))) as Z.
  apply (either _ _ _ _ _ F Z).
  apply (compute _ _ H _ _ _ _ _ _ D).
  assert (T : proper 5 (row i 0)) by (do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia).
  destruct (good_tap _ _ H 5 _ ltac:(lia) T) as [U V].
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
  change (value 1 (Z.land ((Z.b2z (pick st 5 (row i 0) mod 2^5 =? 9) mod 2) mod 2) 1) =
    value 1 (Z.b2z (pick st 5 (row i 0) =? 9))).
  rewrite (Z.mod_small _ _ U). destruct (_ =? _);reflexivity.
Qed.
Lemma evaluate i s : (i<8)%nat -> valid i s -> flag st (Reclaim.before i) = allowed st i.
Proof.
  intros I (F & C & R & A).
  pose proof (gate_neg _ _ H _ _ _ _ _ C (fault_logic _ _ I F)) as X.
  assert (Z : proper 1 (mask i)).
  { split;[vm_compute;auto|]. cbn. lia. }
  pose proof (bit_at _ Z) as M. pose proof (field_at i 85 I ltac:(lia)) as Y.
  assert (P : B (id (ready s)) (retire st i && on st i 85)).
  { apply (compute _ _ H _ _ _ _ _ _ R).
    unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite M,Y.
    unfold retire,EdgeRetire.rob_valid. cbn [pick mask offset key].
    destruct (_ =? 1), (on st i 85);reflexivity. }
  exact (ReadRoute.bit_value _ _ _ _ (gate_and _ _ H _ _ _ _ _ _ _ A P X)).
Qed.
Lemma control_logic : flag st 89894 = exceptions st 0.
Proof.
  exact (ReadRoute.bit_value _ _ _ _ (fault_logic 0 control ltac:(lia)
    ltac:(vm_compute;repeat constructor))).
Qed.
End Run.
Lemma checked i : (i<8)%nat -> valid i (lane i).
Proof. do 8 (destruct i;[intros;vm_compute;repeat constructor|]). lia. Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> (i<8)%nat ->
  let st := fst (snapshots j) in
  Dest.write st i =
    (allowed st i && negb (CsrIrq.taken st) && Z.testbit (word st 183665) (Z.of_nat i)
      && negb (Dest.dest st i =? 0) && (Dest.dest st i <? 32)).
Proof.
  intros L I st. destruct (at_edge _ _ _ _ L) as [d H].
  unfold Dest.write. rewrite (Reclaim.permission d st H i I). unfold Reclaim.enabled.
  now rewrite (evaluate d st H _ _ I (checked i I)).
Qed.
End RobFlags.
Print Assumptions RobFlags.on_trace.
