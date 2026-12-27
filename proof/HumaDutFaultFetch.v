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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultGate HumaDutLoadDecode.
Module FaultFetch.
Import NpcFetch.
Lemma clear d st : observed d st -> PhysicalGuard.active st -> word st 208728=0 ->
 fetched st=true -> LoadDecode.accepted st=true /\ word st 224154=0 /\ word st 224101=0.
Proof.
 intros H [A _] I Valid.
  pose proof (tap_bit _ _ H 208733 42 277 ltac:(vm_compute;auto)) as VM.
  pose proof (tap_bit _ _ H 209065 160 318 ltac:(vm_compute;auto)) as OK.
  pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as IRQ.
  unfold flag in IRQ. rewrite I in IRQ. change (PhysicalGuard.read d st 208728 false) in IRQ.
  assert (V : PhysicalGuard.read d st 104581 true) by
    exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A).
  pose proof (gate_neg _ _ H 224094 161 438 209065 _ ltac:(vm_compute;reflexivity) OK) as Bad.
  pose proof (gate_and _ _ H 224128 162 369 208733 224094 _ _ ltac:(vm_compute;reflexivity) VM Bad) as Err.
  pose proof (gate_and _ _ H 224140 167 92 104581 224128 _ _ ltac:(vm_compute;reflexivity) V Err) as Act.
  pose proof (gate_drop _ _ H 224154 190 106 208728 224140 _ _ ltac:(vm_compute;reflexivity) IRQ Act) as X.
  pose proof (proj2 (PhysicalGuard.field _ _ _ _ X)) as Y.
  assert (First : PhysicalGuard.read d st 209080 true).
  { apply (compute _ _ H 209080 1 161 437
      (VExprCond (node 208733) (node 209065) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in VM,OK.
    rewrite VM,OK. unfold fetched,vm,valid_page in Valid.
    destruct (flag st 208733),(flag st 209065);try reflexivity;discriminate. }
  assert (High : PhysicalGuard.read d st 209082 true).
  { apply (compute _ _ H 209082 1 0 483
      (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) _ ltac:(vm_compute;reflexivity)). reflexivity. }
  pose proof (gate_and _ _ H 209087 162 367 209080 209082 _ _ ltac:(vm_compute;reflexivity) First High) as Need.
  pose proof (gate_and _ _ H 209124 167 90 209080 209087 _ _ ltac:(vm_compute;reflexivity) First Need) as Both.
  assert (Z1 : PhysicalGuard.read d st 224624 false).
  { apply (compute _ _ H 224624 1 162 368
      (VExprBinOp VBinBAnd (node 209080) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in First. now rewrite First. }
  assert (Z2 : PhysicalGuard.read d st 224625 false).
  { apply (compute _ _ H 224625 1 167 91
      (VExprBinOp VBinBAnd (node 209087) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Need. now rewrite Need. }
  pose proof (gate_or _ _ H 224626 190 105 224624 224625 _ _ ltac:(vm_compute;reflexivity) Z1 Z2) as No.
  pose proof (gate_drop _ _ H 209125 191 81 224626 209124 _ _ ltac:(vm_compute;reflexivity) No Both) as Fetch.

  pose proof (gate_and _ _ H 224100 191 82 104581 224626 _ _ ltac:(vm_compute;reflexivity) V No) as Z.
  pose proof (gate_drop _ _ H 224101 193 304 208728 224100 _ _ ltac:(vm_compute;reflexivity) IRQ Z) as Access.
  split.
  - unfold LoadDecode.accepted. rewrite (ReadRoute.bit_value _ _ _ _ Fetch). unfold flag. rewrite I. reflexivity.
  - split;[|exact (FaultGate.zero _ _ _ Access)].
    unfold word. rewrite Y. unfold fetched,vm,valid_page in Valid.
    destruct (flag st 208733),(flag st 209065);try reflexivity;discriminate.
Qed.
End FaultFetch.
