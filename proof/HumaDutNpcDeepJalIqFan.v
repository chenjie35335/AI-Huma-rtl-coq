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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqGroup.
Import WalkIqFlat NpcDeepJalIqGroup.
Module NpcDeepJalIqFan.
Fixpoint choose b k :=
  match b with Cat l r => match choose l k with Some q => Some q | None => choose r k end
  | Wire n t => if key t =? k then match offset t with None => Some b | _ => None end else None
  | _ => None end.
Fixpoint wires (e:RV.expr) :=
  match e with
  | VExprId k => match choose group k with Some b => b | None => Zero 0 end
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r => Cat (wires l) (wires r)
  | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some n) _))) => Zero n
  | VExprPriSelectConstRange _ _ _ => Wire 16 (Tap 160139 32 (Some 0) 504 357)
  | _ => Zero 0 end.
Definition fan := Eval vm_compute in
  match row_at cells 519 0 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _
      (VExprBinOp VBinBOr (VExprBinOp VBinBAnd _ rhs) _)) _)) => wires rhs
  | _=>Zero 0 end.
Lemma shape : width fan=9872 /\ flat fan=flat (double 4) /\ sized fan=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque fan.
Fixpoint bits n := match n with O=>617 | S m=>bits m + bits m end.
Fixpoint repeat_bus x n := match n with O=>x | S m=>parts (repeat_bus x m) (repeat_bus x m) (bits m) (bits m) end.
Lemma dup st n : width (double n) = bits n /\
  val st (double n) = repeat_bus (val st group) n.
Proof.
  induction n as [|n [W X]]; [cbn [double repeat_bus bits];split;reflexivity|].
  cbn [double width val repeat_bus bits]. rewrite W,X. split;reflexivity.
Qed.
Lemma copies d st : observed d st ->
  good d st 9872 (expr fan) (repeat_bus (source st) 4).
Proof.
  intro H. destruct shape as [W [F S0]].
  destruct (equal d st fan (double 4) H W F S0 many) as [A E].
  pose proof (evaluate d st fan H A) as X. rewrite W,E,(proj2 (dup st 4)) in X.
  exact X.
Qed.
End NpcDeepJalIqFan.
