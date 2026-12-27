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
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutReadRoute HumaDutReadTree HumaDutArbBus.
Import LoadLogic.
From Huma Require Import HumaDutWalkNextBare HumaDutWalkNextBareIdle HumaDutStqWrite
  HumaDutPrfEdge HumaDutWalkNextBareMissMux HumaDutWalkNextBareMissStep HumaDutWalkNextBareMissTrace.
Import ArbBus StqWrite WalkMissMux.
From Huma Require Import HumaDutWalkNextBareGroup HumaDutMatchFtqLogic.
Module WalkIqFlat.
(* The flattened wire list survives Yosys rebalancing of concatenations. *)
Fixpoint flat b : list ArbBus.bus :=
  match b with Cat l r => (flat r ++ flat l)%list | x => [x] end.
Fixpoint line st xs i :=
  match xs with
  | [] => false
  | x::ys => if i <? width x then Z.testbit (val st x) i else line st ys (i-width x)
  end.
Lemma shift st b xs i : 0<=i -> valid b ->
  line st (flat b ++ xs)%list i =
    if i <? width b then Z.testbit (val st b) i else line st xs (i-width b).
Proof.
  revert xs i. induction b as [| |l L r R];intros xs i I X;[reflexivity|reflexivity|].
  destruct X as (P & Q & U & V). cbn [flat width val]. rewrite <- app_assoc,R by assumption.
  unfold parts. rewrite Z.lor_spec. destruct (i <? width r) eqn:E.
  - apply Z.ltb_lt in E. rewrite (proj2 (Z.ltb_lt i (width l+width r)) ltac:(lia)).
    rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. reflexivity.
  - apply Z.ltb_ge in E. rewrite L by (try lia;assumption).
    replace (i-width r-width l) with (i-(width l+width r)) by lia.
    destruct (i <? width l + width r) eqn:F.
    + apply Z.ltb_lt in F. rewrite (proj2 (Z.ltb_lt (i-width r) (width l)) ltac:(lia)).
      rewrite Z.shiftl_spec,(Z.mod_pow2_bits_high (val st r)),Z.mod_pow2_bits_low,orb_false_r by lia. reflexivity.
    + apply Z.ltb_ge in F. rewrite (proj2 (Z.ltb_ge (i-width r) (width l)) ltac:(lia)). reflexivity.
Qed.
Lemma combine b : valid b -> Forall valid (flat b).
Proof.
  induction b as [| |l L r R];intro X;[constructor;auto|constructor;auto|].
  apply Forall_app. split;[apply R;exact (proj1 (proj2 X))|apply L;exact (proj1 X)].
Qed.
Fixpoint sized b :=
  match b with Cat l r => sized l && sized r && (0 <? width l) &&
    (0 <? width r) && (width r <? 2^32) | _ => true end.
Lemma restore b : sized b=true -> Forall valid (flat b) -> valid b.
Proof.
  induction b as [| |l L r R];intros X V;[inversion V;assumption|inversion V;assumption|].
  cbn [sized] in X. rewrite !andb_true_iff,!Z.ltb_lt in X.
  apply Forall_app in V. cbn [valid]. tauto.
Qed.
Lemma equal d st a b : observed d st -> width a=width b -> flat a=flat b ->
  sized a=true -> valid b -> valid a /\ val st a=val st b.
Proof.
  intros H W K P B. assert (A:valid a) by (apply restore;[exact P|rewrite K;now apply combine]).
  split;[exact A|]. pose proof (proj1 (evaluate d st _ H A)) as X.
  pose proof (proj1 (evaluate d st _ H B)) as Y. rewrite W in X.
  apply Z.bits_inj'. intros i I. destruct (i <? width b) eqn:E.
  - pose proof (shift st a [] _ I A) as F. rewrite K,W,E,(shift st b [] _ I B),E in F. symmetry;exact F.
  - apply Z.ltb_ge in E. rewrite <- (Z.mod_small _ _ X), <- (Z.mod_small _ _ Y).
    assert (0<width b) by (clear - B; destruct b;cbn [valid width] in *;intuition lia).
    now rewrite !Z.mod_pow2_bits_high by lia.
Qed.
Fixpoint double (n:nat) := match n with O=>WalkGroup.group|S m=>Cat (double m) (double m) end.
Lemma many : valid (double 4).
Proof.
  assert (A:valid (double 0)) by exact (proj1 WalkGroup.layout).
  assert (B:valid (double 1)) by (split;[exact A|split;[exact A|vm_compute;repeat constructor;discriminate]]).
  assert (C:valid (double 2)) by (split;[exact B|split;[exact B|vm_compute;repeat constructor;discriminate]]).
  assert (D:valid (double 3)) by (split;[exact C|split;[exact C|vm_compute;repeat constructor;discriminate]]).
  split;[exact D|split;[exact D|vm_compute;repeat constructor;discriminate]].
Qed.
End WalkIqFlat.
