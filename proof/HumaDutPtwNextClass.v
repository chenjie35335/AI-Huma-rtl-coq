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
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextMisaligned.
From Huma Require HumaPtw.
From HumaPtw Require Verification.
Module PtwClass.
Definition faulty st := flag st 328472.
Definition leaf st := flag st 328473.
Definition classified z l :=
  match HumaPtw.dut_kind z l with
  | HumaPtw.Invalid => true
  | _ => false
  end.
Section Classifier.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma labels :
  faulty st=classified (raw st) (top st) /\
  leaf st=(negb (bad st) && (enc st && negb (HumaPtw.mismatch (raw st) (top st)))).
Proof.
  destruct (controls _ _ H) as [A C].
  assert (F: B 328472 (if bad st then true else if enc st then flag st 328476 else negb (top st))).
  { assert (V:row_at cells 817 478 = Some (assignment 328472 1
      (VExprCond (node 177486) (RV.lit 1 1) (node 328467)))) by (vm_compute;reflexivity).
    destruct (bad st).
    - exact (ReadTree.select_bit _ _ H _ _ _ _ _ _ true true _ V A
      ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 328467 817 393 ltac:(vm_compute;auto)))).
    - assert (K:B 328466 (if enc st then flag st 328476 else negb (top st))).
      { pose proof (tap_bit _ _ H 328476 817 217 ltac:(vm_compute;auto)) as R.
        assert (M:row_at cells 817 305 = Some (assignment 328466 1
          (VExprCond (node 177487) (node 328476) (node 328465)))) by (vm_compute;reflexivity).
        destruct (enc st).
        + exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ M C R
            (tap_bit _ _ H 328465 812 702 ltac:(vm_compute;auto))).
        + pose proof (ReadTree.select_bit _ _ H 328463 811 430 177481 (RV.lit 1 0) (RV.lit 1 1)
              (top st) false true ltac:(vm_compute;reflexivity)
              (tap_bit _ _ H 177481 811 336 ltac:(vm_compute;auto))
              ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as T.
          pose proof (pass _ _ H U 328464 812 401 177487 381100 328463 8 504 _
            ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) C T) as P.
          pose proof (pass _ _ H U 328465 812 702 177486 381101 328464 8 505 _
            ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A P) as Y.
          exact (ReadRoute.logic_mux _ _ H _ _ _ _ _ _ _ _ _ M C R Y). }
      pose proof (pass _ _ H U 328467 817 393 177486 381102 328466 8 506 _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A K) as X.
      exact (ReadTree.select_bit _ _ H _ _ _ _ _ _ false true _ V A
        ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ X)). }
  assert (Leaf:B 328473 (negb (bad st) && (if enc st then negb (flag st 328476) else false))).
  { destruct (bad st).
    - exact (gate_drop _ _ H 328473 817 561 177486 328469 _ _ ltac:(vm_compute;reflexivity) A
       (tap_bit _ _ H 328469 817 477 ltac:(vm_compute;auto))).
    - pose proof (invert _ _ H 177499 817 304 (node 328476) _
       ltac:(vm_compute;reflexivity) (tap_bit _ _ H 328476 817 217 ltac:(vm_compute;auto))) as I.
      pose proof (ReadTree.select_bit _ _ H 328468 817 392 177487 (node 177499) (RV.lit 1 0)
       _ _ false ltac:(vm_compute;reflexivity) C (ReadTree.good_bit _ _ _ _ I)
       ltac:(split;[cbn;lia|reflexivity])) as J.
      pose proof (pass _ _ H U 328469 817 477 177486 381103 328468 8 507 _
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) A J) as Y.
      exact (gate_drop _ _ H 328473 817 561 177486 328469 _ _ ltac:(vm_compute;reflexivity) A Y). }
  unfold faulty,leaf. rewrite (ReadRoute.bit_value _ _ _ _ F),(ReadRoute.bit_value _ _ _ _ Leaf),
    (PtwMisaligned.alignment _ _ H).
  unfold classified,HumaPtw.dut_kind. change (HumaPtw.bad_pte (raw st)) with (bad st).
  change (HumaPtw.encoded (raw st)) with (enc st).
  destruct (bad st),(enc st),(HumaPtw.mismatch (raw st) (top st)),(top st);split;reflexivity.
Qed.
End Classifier.
Lemma code d st : observed d st -> routed d st ->
  (faulty st,pointer st,leaf st) =
  match HumaPtw.dut_kind (raw st) (top st) with
  | HumaPtw.Invalid => (true,false,false)
  | HumaPtw.Table => (false,true,false)
  | HumaPtw.Leaf => (false,false,true)
  end.
Proof.
  intros H U. destruct (labels _ _ H U) as [F G].
  rewrite F,G,(proj1 (decision _ _ H U)).
  assert (D : HumaWalkChecker.dut_descend (raw st) = negb (bad st) && negb (enc st)).
  { unfold HumaWalkChecker.dut_descend,bad,enc.
    destruct (Z.testbit (raw st) 0), (Z.testbit (raw st) 1),
      (Z.testbit (raw st) 2), (Z.testbit (raw st) 3);reflexivity. }
  rewrite D. unfold classified,HumaPtw.dut_kind.
  change (HumaPtw.bad_pte (raw st)) with (bad st). change (HumaPtw.encoded (raw st)) with (enc st).
  destruct (bad st),(enc st),(HumaPtw.mismatch (raw st) (top st)),(top st);reflexivity.
Qed.
#[local] Existing Instance CircuitNotation.generated_vids.
#[local] Existing Instance CircuitNotation.generated_vidops.
Theorem classifier start env snaps k :
  DutTrace.legal start env snaps k ->
  let st:=fst (snaps k) in
  exists snap, Verification.generated_cycle (HumaPtw.stim (raw st) (top st)) HMapEmpty snap /\
    sfind CircuitNotation.SignalIds.fault (fst snap)=Sret (HumaPtw.flag (faulty st)) /\
    sfind CircuitNotation.SignalIds.pointer (fst snap)=Sret (HumaPtw.flag (pointer st)) /\
    sfind CircuitNotation.SignalIds.leaf (fst snap)=Sret (HumaPtw.flag (leaf st)) /\
    sfind CircuitNotation.SignalIds.ppn (fst snap)=Sret (HumaPtw.vector (bitSlice (raw st) 10 30) 20) /\
    sfind CircuitNotation.SignalIds.perm (fst snap)=Sret (HumaPtw.vector (bitSlice (raw st) 0 8) 8).
Proof.
  intros L st. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
  destruct (HumaPtw.pte_all_inputs _ (top st) (raw_size _ _ H)) as [snap [Cycle Pins]].
  exists snap. split;[exact Cycle|].
  pose proof (code _ _ H U) as C.
  destruct (HumaPtw.dut_kind (raw st) (top st));injection C as F P T;rewrite F,P,T;exact Pins.
Qed.
End PtwClass.
