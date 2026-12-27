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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
Module PtwEdge.
Definition ppn st := word st 271568.
Definition saved_addr st := word st 232807.
Definition saved_raw st := word st 232808.
Definition event_addr st := word st 341012.
Definition grant_addr st := word st 232764.
Definition descend st := hit st && (top st && HumaWalkChecker.dut_descend (raw st)).
Definition page_of z := z / 2^10 mod 2^20.

(* In the joined circuit the memory and core clocks advance together.
   Each register has a pair of guards for rst_n and the constant enable.
   The undefined inputs to dead arms are never required to be zero. *)
Record bank := Bank {
  flop:link; sink:link; gate:link; hole:link; ce:link; inner:link;
  src:link; guard:link; false_in:link; false_en:link
}.
Definition skip (b:bank) w :=
  drives (gate b) w (VExprCond (node 2) (op (ce b)) (op (hole b))) /\
  input_at (id (hole b)) (page (hole b)) (idx (hole b)) /\
  drives (ce b) w (VExprCond (RV.lit 1 1) (op (inner b)) (op (flop b))) /\
  drives (inner b) w (VExprCond (node 2) (op (guard b)) (op (false_in b))) /\
  input_at (id (false_in b)) (page (false_in b)) (idx (false_in b)) /\
  drives (guard b) w (VExprCond (RV.lit 1 1) (op (src b)) (op (false_en b))) /\
  input_at (id (false_en b)) (page (false_en b)) (idx (false_en b)).
Definition circuit (b:bank) w :=
  saves (flop b) w (sink b) /\ drives (sink b) w (keep w (op (gate b))) /\ skip b w.
Definition p := Bank (L 271568 874 316) (L 328431 817 307) (L 328422 817 219)
  (L 381089 8 493) (L 328421 817 127) (L 328413 817 35) (L 328411 816 582)
  (L 328412 816 815) (L 381084 8 488) (L 381083 8 487).
Definition a := Bank (L 232807 846 841) (L 341026 817 309) (L 341022 817 221)
  (L 386502 10 1416) (L 341017 817 129) (L 341011 817 37) (L 341005 816 585)
  (L 341006 816 817) (L 386497 10 1411) (L 386496 10 1410).
Definition r := Bank (L 232808 846 842) (L 341025 817 308) (L 341016 817 220)
  (L 386500 10 1414) (L 341015 817 128) (L 341004 817 36) (L 341001 816 584)
  (L 341003 816 816) (L 386495 10 1409) (L 386494 10 1408).
Definition g := Bank (L 232764 846 798) (L 341027 811 424) (L 341024 811 334)
  (L 386503 10 1417) (L 341023 811 242) (L 341014 811 91) (L 341012 810 71)
  (L 341013 811 1) (L 386499 10 1413) (L 386498 10 1412).
Section Transfer.
Variables d st other after:State.
Variable running:bool.
Hypotheses (H:observed d st) (U:routed d st)
  (R:rd d st 2 = value 1 (Z.b2z running))
  (J:observed other st) (D:DutEdge.updates other st after).
Lemma advance b w x : circuit b w -> 0<w -> good d st w (op (src b)) x ->
  word after (id (flop b)) = if running then x else 0.
Proof.
  intros (L0 & L1 & A & B & C & E & F & G & I) W [X S].
  pose proof (width_of _ _ _ L1) as K.
  assert (T:atwidth (flop b) w) by (unfold atwidth,located;rewrite L0;split;reflexivity).
  destruct (PhysicalPc.get _ _ H _ _ _ _ T) as [_ Old].
  assert (Y:exists y, 0<=y<2^w /\ rd d st (id (gate b)) = value w y /\ (running=true -> y=x)).
  { destruct running.
    - exists x. split; [exact X|]. split; [|auto].
      pose proof (mux_value d st H _ _ _ _ (RV.lit 1 1) _ _ x G W X eq_refl S (U _ _ _ I)) as V.
      pose proof (mux_value d st H _ _ _ _ (node 2) _ _ x E W X R V (U _ _ _ F)) as V1.
      pose proof (mux_value d st H _ _ _ _ (RV.lit 1 1) _ _ x C W X eq_refl V1 (ex_intro _ _ Old)) as V2.
      exact (mux_value d st H _ _ _ _ (node 2) _ _ x A W X R V2 (U _ _ _ B)).
    - destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A)) as [Y V].
      eexists. split; [exact Y|]. split; [exact V|discriminate]. }
  destruct Y as (y & Y & V & Eq).
  pose proof (masked_value d st H _ w (op (gate b)) running y L1 W Y R V) as P.
  rewrite (proj1 (typed _ _ H _ _ _ _ K)) in P.
  unfold word. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ J D L0 K W),P.
  destruct running; [exact (Eq eq_refl)|reflexivity].
Qed.
End Transfer.
Lemma wired : circuit p 20 /\ circuit a 32 /\ circuit r 32 /\ circuit g 32.
Proof. vm_compute;repeat split. Qed.
End PtwEdge.
