From Huma Require HumaAllWires.
From Coq Require Import List ZArith Bool PeanoNat Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame HumaRefShape.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Opaque bound ports_n count_n RV.generated_decls RV.settled_signals.
Fixpoint supported_expr (e : @VExpr nat) : bool :=
  match e with
  | VExprId k => Nat.ltb k bound
  | VExprPriLiteral _ => true
  | VExprBinOp _ a b | VExprCast a b | VExprPriSelect a b =>
      supported_expr a && supported_expr b
  | VExprUniOp _ a | VExprSystemTfCall _ [a] => supported_expr a
  | VExprCond a b c | VExprPriSelectConstRange a b c =>
      supported_expr a && supported_expr b && supported_expr c
  | _ => false
  end.

Definition supported_drive (i : @VModuleItem nat) :=
  match assignment i with Some (_,e) => supported_expr e | _ => false end.
Lemma supported_check : forallb supported_drive assigns = true.
Proof. vm_compute. reflexivity. Qed.
Lemma only_drivers : Forall (fun i => exists k e, assignment i = Some (k,e)) assigns.
Proof.
  apply Forall_forall. intros i M. pose proof (proj1 (forallb_forall _ _) supported_check i M) as C.
  unfold supported_drive in C. destruct (assignment i) as [[k e]|]; [eauto|discriminate].
Qed.
Lemma external_bound : forallb (fun x => Nat.ltb (driver_id x) ports_n) external = true.
Proof. vm_compute. reflexivity. Qed.
Lemma external_unique :
  HumaAllWires.unique_ids (map N.of_nat (map driver_id external)) = true.
Proof. vm_compute. reflexivity. Qed.
