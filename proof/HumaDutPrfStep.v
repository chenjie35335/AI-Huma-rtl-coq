From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutArbHistory HumaDutArbWriter HumaDutPrfWriter HumaDutUStep HumaDutUValue HumaDutNoWrite
  HumaDutCsrIrq HumaDutRobWrite HumaDutRobFlags HumaDutRobMask HumaDutWritePath HumaDutCapture HumaDutCapture0.
Module PrfStep.
Definition contract (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let x := NoWrite.insn prev i in
  if CsrIrq.taken prev then True else
  if CsrIrq.synchronous prev then RobWrite.breakpoint prev i else
  if NoWrite.skip x then RobMask.writes prev i = false else
  match UValue.write st x (Capture.prior prev i pc pc_in) with
  | None => RobMask.writes prev i = false
  | Some y => RobFlags.on prev i 85 = true /\ RobFlags.exceptions prev i = false /\
    RobFlags.on prev i 86 = false /\ Dest.dest prev i = WritePath.field prev i /\
    ArbHistory.produces snapshots j i y
  end.
Local Opaque UValue.write.
Theorem equivalent start env snapshots j i :
  DutTrace.legal start env snapshots (S j) ->
  (contract snapshots j i <-> UStep.contract (fst (snapshots j)) (fst (snapshots (S j))) i).
Proof.
  intro L. unfold contract,UStep.contract,UStep.normal.
  destruct (CsrIrq.taken _);[reflexivity|].
  destruct (CsrIrq.synchronous _);[reflexivity|].
  destruct (NoWrite.skip _);[reflexivity|].
  destruct (UValue.write _ _ _) as [y|];[|reflexivity].
  rewrite (ArbHistory.equivalent _ _ _ _ i y L),(ArbWriter.equivalent _ _ _ _ i y L),(PrfWriter.exact_value _ _ _ _ i y L). reflexivity.
Qed.
End PrfStep.
