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
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrob HumaDutStqWrite.
From Huma Require Import HumaDutPipelineDrobMatrix HumaDutPtwNextDrobRead HumaDutPtwNextHit.
Module PipelineDrobGate.
Import PipelineDrobMatrix.
Import Select ArbBus.
Definition pin k:=Tap k 1 None 846 (Z.to_nat (k-231966)).
Fixpoint tree (e:RV.expr) :=
  match e with
  | VExprId k => Wire 1 (pin k)
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r => Cat (tree l) (tree r)
  | _ => Zero 0 end.
Definition array := Eval vm_compute in
  match row_at cells 218 498 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprBinOp VBinShr e _)) _)) => tree e
  | _=>Zero 0 end.
Lemma registers : valid array.
Proof. apply PtwLineArray.sound. vm_compute;reflexivity. Qed.
Lemma total : width array=128.
Proof. vm_compute;reflexivity. Qed.
Lemma layout q : 0 <= q < 128 ->
  ArbBus.field array q 1 =Some (Some (pin (bank q))).
Proof.
  intros H. replace q with (Z.of_nat (Z.to_nat q)) by lia.
  assert (B : (Z.to_nat q < 128)%nat) by lia.
  remember (Z.to_nat q) as i. do 128 (destruct i;[vm_compute;reflexivity|]). lia.
Qed.
Local Opaque array.
Definition addr:=t (L 57950 217 42) 147 27.
Definition port:=VExprBinOp VBinShr (expr array) (VExprBinOp VBinMul (tap_expr 7 addr) (RV.num 1)).
Lemma drive:drives (L 199098 218 498) 1 port.
Proof. vm_compute;reflexivity. Qed.
End PipelineDrobGate.
