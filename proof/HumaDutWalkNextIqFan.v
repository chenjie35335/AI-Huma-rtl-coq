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
From Huma Require Import HumaDutWalkNextIqFlat. Import WalkIqFlat. Module WalkIqFan.
Fixpoint choose b k :=
  match b with Cat l r => match choose l k with Some q => Some q | None => choose r k end
  | Wire n t => if key t =? k then Some b else None
  | _ => None end.
Fixpoint wires (e:RV.expr) :=
  match e with
  | VExprId k => match choose WalkGroup.group k with Some b => b | None => Zero 0 end
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r => Cat (wires l) (wires r)
  | _ => Zero 0 end.
Definition fan := Eval vm_compute in
  match row_at cells 804 276 with
  | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _
      (VExprBinOp VBinBOr (VExprBinOp VBinBAnd _ rhs) _)) _)) => wires rhs
  | _=>Zero 0 end.
Lemma shape : width fan=7152 /\ flat fan=flat (double 4) /\ sized fan=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque fan.
Lemma dup st n : width (double n) = MatchFtqBus.width n /\
  val st (double n) = MatchFtqBus.copies (val st WalkGroup.group) n.
Proof.
  induction n as [|n [W X]]; [split;reflexivity|].
  cbn [double width val MatchFtqBus.copies MatchFtqBus.width]. rewrite W,X. split;reflexivity.
Qed.
Lemma copies d st : observed d st ->
  good d st 7152 (expr fan) (MatchFtqBus.copies (WalkGroup.source st) 4).
Proof.
  intro H. destruct shape as [W [F S0]].
  destruct (equal d st fan (double 4) H W F S0 many) as [A E].
  pose proof (evaluate d st fan H A) as X. rewrite W,E,(proj2 (dup st 4)) in X.
  rewrite (WalkGroup.signal _ _ H). exact X.
Qed.
End WalkIqFan.
